import Solana.Sbpf
import Encoding.Hex

/-! Replay percolator's sBPF v3 exchange flow on pinned Agave inputs.

The input bundle holds only the program table, sysvars, instruction bytes
and pre-state. Each instruction starts from its own Agave snapshot. Prints
one TSV row per instruction with the outcome, compute units, return buffer,
invocations, logs and complete post-accounts for byte-wise comparison. -/

structure Cursor where
  bytes : ByteArray
  offset : Nat
  deriving Inhabited

def Cursor.take (c : Cursor) (n : Nat) : ByteArray × Cursor :=
  if c.offset + n > c.bytes.size then
    panic! "truncated percolator fixture"
  else
    (c.bytes.extract c.offset (c.offset + n), { c with offset := c.offset + n })

def Cursor.field (c : Cursor) : ByteArray × Cursor :=
  let (size, next) := c.take 4
  next.take (Wire.u32 size 0).toNat

def Cursor.count (c : Cursor) : Nat × Cursor :=
  let (size, next) := c.take 4
  ((Wire.u32 size 0).toNat, next)

def printReplay (name : String) (st : Sbpf.State) (metas : Array Sbpf.Meta) : IO Unit := do
  let mut trace := ""
  for frame in st.trace do
    trace := trace ++ s!"{Hex.encode frame.program}:{frame.depth},"
  let mut logs := ""
  for line in st.logs do
    logs := logs ++ Hex.encode line.toUTF8 ++ ","
  -- Agave tags an empty return buffer with the last program entered.
  let mut returnData := st.returnData
  if returnData.size == 0 && st.trace.size > 0 then
    returnData := st.trace[st.trace.size - 1]!.program
  let mut row := s!"{name}\t{Sbpf.outcome st}\t{st.units}\t{Hex.encode returnData}\t{trace}\t{logs}"
  for mt in metas do
    let a := st.accounts[mt.index]!
    let executable := if a.executable then "1" else "0"
    row := row ++ s!"\t{Hex.encode a.key}:{Hex.encode a.owner}:{a.lamports}:{executable}:{Hex.encode a.data}"
  IO.println row

def main : IO Unit := do
  let bytes ← IO.FS.readBinFile "tests/percolator/replay.bin"
  let initial : Cursor := ⟨bytes, 0⟩
  let (magic, rest) := initial.take 4
  if magic != "PRC1".toUTF8 then
    IO.eprintln "invalid percolator fixture header"
    IO.Process.exit 1
  let (programCount, rest) := rest.count
  let mut cursor := rest
  let mut machine := Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000
  for _ in [0:programCount] do
    let (id, rest) := cursor.take 32
    let (version, rest) := rest.count
    let (path, rest) := rest.field
    cursor := rest
    let program := Sbpf.load (← IO.FS.readBinFile (String.fromUTF8! path))
    if program.error != "" || program.version != version then
      IO.eprintln s!"{String.fromUTF8! path}: sBPF v{program.version}, {program.error}"
      IO.Process.exit 1
    machine := machine.add id program

  let (instructionCount, rest) := cursor.count
  cursor := rest
  for _ in [0:instructionCount] do
    let (name, rest) := cursor.field
    let (id, rest) := rest.take 32
    let (data, rest) := rest.field
    let (context, rest) := rest.take 48
    let (rent, rest) := rest.field
    let (accountCount, rest) := rest.count
    cursor := rest
    let clock : Sbpf.Clock := ⟨Wire.u64 context 0, Wire.u64 context 8, Wire.u64 context 16,
      Wire.u64 context 24, Wire.u64 context 32⟩
    let sv := { machine.sysvars with rent := rent }
    let m0 := { machine with clock := clock }
    let m1 := { m0 with budget := Wire.u64 context 40 }
    let m := { m1 with sysvars := sv }
    let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity accountCount
    let mut metas : Array Sbpf.Meta := Array.emptyWithCapacity accountCount
    for _ in [0:accountCount] do
      let (key, rest) := cursor.take 32
      let (owner, rest) := rest.take 32
      let (header, rest) := rest.take 9
      let (contents, rest) := rest.field
      cursor := rest
      let flags := header[8]!
      let mut index := Sbpf.findAccount accounts key
      if index == Sbpf.notFound then
        index := accounts.size
        accounts := accounts.push ⟨key, owner, Wire.u64 header 0, contents, flags &&& 4 != 0⟩
      metas := metas.push ⟨index, flags &&& 1 != 0, flags &&& 2 != 0⟩
    let st := Sbpf.process m accounts id metas data
    printReplay (String.fromUTF8! name) st metas

  if cursor.offset != bytes.size then
    IO.eprintln "trailing bytes in percolator fixture"
    IO.Process.exit 1
