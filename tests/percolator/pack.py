#!/usr/bin/env python3
"""Validate Agave fixtures, pack input-only replay bytes and referee Lean's TSV."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import struct

ROOT = Path(__file__).resolve().parents[2]
REPLAY = ROOT / "tests/percolator/replay.bin"
EXPECTED = ROOT / "tests/expected/percolator.txt"
ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
NAMES = """
init-dex create-market init-adapter init-long deposit-long init-short deposit-short
open-long-short oracle-small-move oracle-clamp refresh-long refresh-short reduce-only
withdraw set-oracle-adapter adapter-crank refresh-long-for-matcher refresh-short-for-matcher
init-matcher set-portfolio-matcher trade-through-matcher init-reward init-hlp
""".split()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unhex(value, size=None):
    data = bytes.fromhex(value)
    require(value == data.hex(), f"noncanonical hex ({len(value)} characters)")
    require(size is None or len(data) == size, f"expected {size} bytes, got {len(data)}")
    return data


def key_from_base58(value):
    integer = 0
    for character in value:
        integer = integer * 58 + ALPHABET.index(character)
    prefix = b"\0" * (len(value) - len(value.lstrip("1")))
    key = prefix + integer.to_bytes((integer.bit_length() + 7) // 8, "big")
    require(len(key) == 32, "invalid invocation key")
    return key.hex()


def sums(path):
    return {file: digest for digest, file in map(str.split, path.read_text().splitlines())}


def programs(fixture_dir):
    token_dir = ROOT / "tests/programs"
    program_dir = token_dir / "percolator"
    app_sums = sums(program_dir / "SHA256SUMS")
    token_sums = sums(token_dir / "SHA256SUMS")
    token_files = {
        "pinocchio_token_program.so",
        "spl_token_2022-10.0.0.so",
        "spl_associated_token_account-1.1.1.so",
    }
    rows = json.loads((fixture_dir / "programs.json").read_bytes())
    require(len(rows) == 8 and {p["file"] for p in rows} == app_sums.keys() | token_files,
            "unexpected program set")
    ids = set()
    for program in rows:
        file = program["file"]
        key = unhex(program["id"], 32)
        require(key not in ids, f"duplicate program ID for {file}")
        ids.add(key)
        if file in app_sums:
            original = program_dir / file
            expected, version = app_sums[file], 3
        else:
            original = token_dir / file
            expected, version = token_sums[file], 0
        program["path"] = original.relative_to(ROOT).as_posix()
        elf = original.read_bytes()
        require(hashlib.sha256(elf).hexdigest() == expected == program["sha256"], file)
        require(elf[:4] == b"\x7fELF" and struct.unpack_from("<I", elf, 48)[0]
                == version == program["version"], f"{file}: unexpected ELF version")
    return rows


def logs_and_calls(fixture):
    name = fixture["name"]
    result = fixture["result"]
    logs = []
    calls = []
    root_units = []
    for line in result["logs"]:
        if line.startswith("Program log: "):
            logs.append(line.removeprefix("Program log: "))
        elif line.startswith("Program data: "):
            logs.append("data: " + line.removeprefix("Program data: "))
        elif match := re.fullmatch(r"Program (\w+) invoke \[(\d+)\]", line):
            calls.append((key_from_base58(match[1]), int(match[2])))
        elif match := re.fullmatch(r"Program (\w+) consumed (\d+) of (\d+) compute units", line):
            if key_from_base58(match[1]) == fixture["program_id"] and int(match[3]) == fixture["compute_budget"]:
                root_units.append(int(match[2]))
        elif not re.fullmatch(r"Program (?:\w+ (?:success|failed: .+)|return: \w+ .*)", line):
            raise ValueError(f"{name}: unclassified Agave log {line!r}")
    require(calls and calls[0] == (fixture["program_id"], 1), f"{name}: incorrect root call")
    require(root_units == [result["units"]], f"{name}: CU metadata disagrees with runtime log")
    empty_return = result["return_data"]
    if not empty_return["data"]:
        require(empty_return["program_id"] == calls[-1][0], f"{name}: empty return tag")
    return logs, calls


def account_fields(account):
    return (unhex(account["key"], 32), unhex(account["owner"], 32), account["lamports"],
            account["executable"], unhex(account["data"]))


def state_word(fixture, index, offset, width=8, before=False):
    accounts = fixture["accounts"] if before else fixture["result"]["accounts"]
    return int.from_bytes(unhex(accounts[index]["data"])[offset:offset+width], "little")


def fixtures(fixture_dir, program_rows):
    by_id = {p["id"]: p["file"] for p in program_rows}
    paths = sorted(fixture_dir.glob("[0-9]*.json"))
    require([p.stem for p in paths] == [f"{i:02}-{n}" for i, n in enumerate(NAMES, 1)],
            "fixture count, order or filenames differ from the scenario")
    rows = []
    for path, name in zip(paths, NAMES):
        fixture = json.loads(path.read_bytes())
        require(fixture["schema"] == 1 and fixture["name"] == name, path.name)
        require(fixture["program_id"] in by_id, f"{name}: unknown program")
        unhex(fixture["data"])
        unhex(fixture["rent"], 17)
        require(len(fixture["clock"]) == 5 and fixture["compute_budget"] == 200_000, name)
        result = fixture["result"]
        unhex(result["return_data"]["program_id"], 32)
        unhex(result["return_data"]["data"])
        logs_and_calls(fixture)
        before, after = fixture["accounts"], result["accounts"]
        require(len(before) == len(after) and before, f"{name}: account count")
        for pre, post in zip(before, after):
            for account in (pre, post):
                key, owner, lamports, executable, data = account_fields(account)
                require(all(isinstance(account[f], bool) for f in
                            ("signer", "writable", "executable", "present")), f"{name}: account flags")
                require(0 <= lamports < 1 << 64, f"{name}: account lamports")
                if not account["present"]:
                    require((owner, lamports, executable, data) == (bytes(32), 0, False, b""),
                            f"{name}: absent account has unexpected bytes")
            require(all(pre[k] == post[k] for k in ("key", "signer", "writable")),
                    f"{name}: account key or privileges changed")
            if not pre["writable"]:
                require(pre == post, f"{name}: read-only account changed")
        if name == "oracle-clamp":
            require(result["error"] == {"variant": "Custom", "code": 104}
                    and result["status"] == "custom error 104"
                    and result["logs"][-1].endswith("failed: custom program error: 0x68")
                    and before == after, "oracle clamp outcome or rollback")
        else:
            require(result["error"] is None and result["status"] == "success"
                    and result["logs"][-1].endswith(" success"), f"{name}: expected a successful flow")
        rows.append(fixture)

    by_name = {f["name"]: f for f in rows}
    require(set(by_id[f["program_id"]] for f in rows) == {p["file"] for p in program_rows if p["version"] == 3},
            "application coverage")
    require(state_word(by_name["oracle-small-move"], 0, 112) == 100_500_000, "small oracle move")
    crank = by_name["adapter-crank"]
    require(state_word(crank, 1, 112, before=True) == 100_500_000
            and state_word(crank, 1, 112) == 101_505_000, "adapter clamp")
    require(state_word(by_name["open-long-short"], 1, 256) == 1_000_000
            and state_word(by_name["reduce-only"], 1, 256) == 750_000, "position quantities")
    trade = by_name["trade-through-matcher"]
    matcher = next(p["id"] for p in program_rows if p["file"] == "matcher.so")
    require((matcher, 2) in logs_and_calls(trade)[1]
            and state_word(trade, 6, 256) == 1_000_000, "matcher CPI or fill quantity")
    return rows


def field(value):
    return struct.pack("<I", len(value)) + value


def pack(program_rows, fixture_rows):
    bundle = bytearray(b"PRC1" + struct.pack("<I", len(program_rows)))
    for program in program_rows:
        bundle += unhex(program["id"], 32) + struct.pack("<I", program["version"])
        bundle += field(program["path"].encode())
    bundle += struct.pack("<I", len(fixture_rows))
    for fixture in fixture_rows:
        bundle += field(fixture["name"].encode()) + unhex(fixture["program_id"], 32)
        bundle += field(unhex(fixture["data"]))
        bundle += struct.pack("<6Q", *fixture["clock"], fixture["compute_budget"])
        bundle += field(unhex(fixture["rent"], 17))
        bundle += struct.pack("<I", len(fixture["accounts"]))
        for account in fixture["accounts"]:
            key, owner, lamports, executable, data = account_fields(account)
            flags = account["signer"] | (account["writable"] << 1) | (executable << 2)
            bundle += key + owner + struct.pack("<QB", lamports, flags) + field(data)
    return bundle


def serialize_reference(fixture):
    result = fixture["result"]
    data = result["return_data"]
    return_hex = data["program_id"] + data["data"]
    logs, calls = logs_and_calls(fixture)
    row = [fixture["name"], result["status"], str(result["units"]), return_hex,
           "".join(f"{key}:{depth}," for key, depth in calls),
           "".join(f"{log.encode().hex()}," for log in logs)]
    for account in result["accounts"]:
        key, owner, lamports, executable, data = account_fields(account)
        row.append(f"{key.hex()}:{owner.hex()}:{lamports}:{int(executable)}:{data.hex()}")
    return row


def compare(raw):
    actual_bytes = raw.read_bytes()
    expected_bytes = EXPECTED.read_bytes()
    actual_lines = actual_bytes.decode().splitlines()
    expected_lines = expected_bytes.decode().splitlines()
    require(len(actual_lines) == len(expected_lines),
            f"expected {len(expected_lines)} replay rows, got {len(actual_lines)}")
    require(len(expected_lines) == len(NAMES), f"{EXPECTED}: unexpected row count")
    matches = 0
    for name, actual_line, expected_line in zip(NAMES, actual_lines, expected_lines):
        actual = actual_line.split("\t")
        expected = expected_line.split("\t")
        require(len(expected) >= 7 and expected[0] == name,
                f"{name}: unexpected reference fields")
        require(len(actual) == len(expected) and actual[0] == expected[0],
                f"{expected[0]}: unexpected replay fields")
        same_accounts = [a == b for a, b in zip(actual[6:], expected[6:])]
        differences = [label for a, b, label in
                       zip(actual[1:6], expected[1:6], ("result", "units", "return", "calls", "logs"))
                       if a != b]
        if not all(same_accounts):
            differences.append("accounts")
        matches += not differences
        accounts = ",".join(f"{i}={'yes' if v else 'no'}" for i, v in enumerate(same_accounts))
        verdict = f"MISMATCH ({', '.join(differences)})" if differences else "MATCH"
        print(f"{actual[0]}: {actual[1]}, {actual[2]} units, {verdict}; post [{accounts}]")
    if matches == len(expected_lines) and actual_bytes != expected_bytes:
        print("MISMATCH (line endings)")
    return int(actual_bytes != expected_bytes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    pack_command = commands.add_parser("pack", help="regenerate the replay bundle and expected TSV")
    pack_command.add_argument("fixture_dir", type=Path, help="directory of generated JSON fixtures")
    compare_command = commands.add_parser("compare", help="compare a Lean run with the expected TSV")
    compare_command.add_argument("raw", type=Path, help="Lean's raw TSV output")
    args = parser.parse_args()
    if args.command == "compare":
        return compare(args.raw)
    program_rows = programs(args.fixture_dir)
    fixture_rows = fixtures(args.fixture_dir, program_rows)
    replay = pack(program_rows, fixture_rows)
    reference = "".join("\t".join(serialize_reference(f)) + "\n" for f in fixture_rows)
    REPLAY.write_bytes(replay)
    EXPECTED.write_bytes(reference.encode())
    print(f"{len(program_rows)} ELF hashes and {len(fixture_rows)} Agave fixtures verified")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
