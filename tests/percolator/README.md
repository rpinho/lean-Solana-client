# Percolator exchange flow

`tests/percolator.lean` replays 23 sBPF v3 instructions from individual
starting snapshots captured with LiteSVM 0.18.2 and Agave 4.3.2. The cases
cover exchange, market and portfolio setup, deposits, paired positions,
oracle price updates and rollback on an over-cap update, position refreshes,
position reduction, withdrawal, calls through the oracle adapter and
matcher, and reward and HLP vault initialization.

## Files

`replay.bin` starts with `PRC1` and a program table of IDs, sBPF versions
and repository-relative binary paths. Instruction records follow with each
instruction's name, program ID, data, five Clock words, compute budget,
Rent bytes and ordered starting accounts. An account contains its key,
owner, lamports, signer/writable/executable bits and data. Counts and
variable field lengths are unsigned 32-bit integers. All integers are
little-endian.

`tests/expected/percolator.txt` has one tab-separated row per instruction
with the name, outcome, compute units, return program ID and data, ordered
invocation IDs and depths, hex-encoded program logs, and one field per
post-instruction account. Each account field contains the key, owner,
lamports, executable bit and data separated by colons.

## Regenerate

From the repository root, use Cargo and Python 3.9 or newer. Add
`--offline` to Cargo when the locked dependencies are already cached.
The generator writes JSON to the supplied directory outside the repository.
The packer verifies the JSON and program hashes, then writes `replay.bin`
and the expected TSV to their paths in the tree.

    work=$(mktemp -d)
    mkdir "$work/fixtures"
    CARGO_TARGET_DIR="$work/target" cargo run --release --locked \
        --manifest-path tests/percolator/gen/Cargo.toml -- "$work/fixtures"
    python3 tests/percolator/pack.py pack "$work/fixtures"

## Run

From the repository root with the official Lean toolchain installed, run
the following commands. The comparison uses the checked-in expected TSV
and checks every byte.

    work=$(mktemp -d)
    lake build
    lake env lean --run tests/percolator.lean > "$work/lean.tsv"
    python3 tests/percolator/pack.py compare "$work/lean.tsv"

Where the repository's native compiler can run, `make test` also picks up
`tests/percolator.lean` and checks its output against the same TSV.
