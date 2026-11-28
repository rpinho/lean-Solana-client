import Solana.Sbpf
import Encoding.Hex

/-- As in tests/sbpf.lean, a header, the code, a section-name table and three section headers.
The flags in the zeroed header give us a version 0 program. -/
def wrap (code : ByteArray) : ByteArray := Id.run do
  let names := Hex.decode "002e74657874002e736873747274616200"
  let table := 64 + code.size + 24
  let mut f := Sbpf.zeros ByteArray.empty (table + 192)
  f := (Hex.decode "7f454c46020101").copySlice 0 f 0 7
  f := Sbpf.storeAt f 16 2 3
  f := Sbpf.storeAt f 18 2 247
  f := Sbpf.storeAt f 24 8 64
  f := Sbpf.storeAt f 40 8 table.toUInt64
  f := Sbpf.storeAt f 60 2 3
  f := Sbpf.storeAt f 62 2 2
  f := code.copySlice 0 f 64 code.size
  f := names.copySlice 0 f (64 + code.size) names.size
  f := Sbpf.storeAt f (table + 64) 4 1
  f := Sbpf.storeAt f (table + 64 + 16) 8 64
  f := Sbpf.storeAt f (table + 64 + 24) 8 64
  f := Sbpf.storeAt f (table + 64 + 32) 8 code.size.toUInt64
  f := Sbpf.storeAt f (table + 128) 4 7
  f := Sbpf.storeAt f (table + 128 + 24) 8 (64 + code.size).toUInt64
  f := Sbpf.storeAt f (table + 128 + 32) 8 names.size.toUInt64
  return f

def report (label : String) (code : ByteArray) (budget : UInt64) : IO Unit := do
  let programId := Sha256.hash "program".toUTF8
  let clock : Sbpf.Clock := ⟨123456789, 0, 0, 0, 0⟩
  let m := (Sbpf.Machine.create clock budget).add programId (Sbpf.parse (wrap code))
  let st := Sbpf.process { m with interpret := true } #[] programId #[] ByteArray.empty
  IO.println s!"{label}: {Sbpf.outcome st}"

def main : IO Unit := do
  -- The initial frame pointer is also the first byte of the first gap.
  report "v0 gap store" (Hex.decode (
    "720a000001000000" ++      -- stb [r10 + 0], 1
    "b700000000000000" ++      -- mov64 r0, 0
    "9500000000000000")) 700  -- exit
  -- Read r10 inside the callee and return the page number as the program error.
  report "v0 callee frame" (Hex.decode (
    "8500000001000000" ++      -- call +1
    "9500000000000000" ++      -- exit
    "bfa0000000000000" ++      -- mov64 r0, r10
    "770000000c000000" ++      -- rsh64 r0, 12
    "9500000000000000")) 150  -- exit
  -- A read that starts in the first frame and ends past it reads the start of the next frame, as in Agave.
  report "v0 read past a frame" (Hex.decode (
    "720affff5a000000" ++      -- stb [r10 - 1], 0x5a
    "69a0ffff00000000" ++      -- ldxh r0, [r10 - 1]
    "9500000000000000")) 42   -- exit
