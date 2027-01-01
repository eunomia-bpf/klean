import Solver.EndToEnd.LinkedBlock
import Solver.EndToEnd.Locked
import Lean

/-! Search over proposed instruction boundaries in fixed-address executables.
The caller replays every accepted slice in the kernel. -/
open Solver.Machine.Image Solver.Isa.Jit Solver.EndToEnd.LinkedBlock

private def executable (img : Image) (pc n : Nat) : Option (List UInt8) := do
  guard (pc < 2^64 && Elf.backed img (BitVec.ofNat 64 pc) n)
  let bytes ← window img (fun _ => true) pc n
  guard (fetch (load img (fun _ => 0)) pc n == bytes)
  return bytes

private def candidate (img : Image) (pc : Nat) (widths : List Nat) : Option Block := do
  let bytes ← executable img pc widths.sum
  let mut rest := bytes
  let mut chunks := []
  for w in widths do
    chunks := ((rest.take w).map UInt8.toBitVec) :: chunks
    rest := rest.drop w
  let xs := chunks.reverse
  guard (rest.isEmpty && accept pc xs)
  return xs

def main (args : List String) : IO Unit := do
  let [path, spans] := args | throw (IO.userError "expected ELF and span list")
  let file ← IO.FS.readBinFile path
  unless le file 16 2 == some 2 && le file 18 2 == some 62 do
    throw (IO.userError "expected x86-64 ET_EXEC")
  let some img := parse file false | throw (IO.userError "invalid ELF64 load map")
  let input ← IO.FS.lines spans
  for line in input do
    if let ["lock", addr, size] := line.splitOn " " then
      let some pc := addr.toNat? | throw (IO.userError "invalid address")
      let some n := size.toNat? | throw (IO.userError "invalid length")
      if let some raw := executable img pc n then
        let ok := Solver.EndToEnd.Locked.accept pc raw
        IO.println ("lock " ++ (Lean.toJson (pc, ok, raw.map UInt8.toNat)).compress)
      continue
    let some (pc :: widths) := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid span list")
    if let some xs := candidate img pc widths then
      IO.println (Lean.toJson (pc, xs.map (List.map BitVec.toNat))).compress
