import Solver.EndToEnd.LinkedWrites
import Solver.EndToEnd.LinkedBound
import Lean

/-! Search over proposed instruction boundaries in fixed-address executables.
The caller replays every accepted slice in the kernel. -/
open Solver.Machine.Image Solver.Isa.Jit Solver.EndToEnd.LinkedBlock

private def candidate (img : Image) (pc : Nat) (widths : List Nat) : Option Block := do
  let n := widths.sum
  guard (pc < 2^64 && Elf.backed img (BitVec.ofNat 64 pc) n)
  let bytes ← window img (fun _ => true) pc n
  guard (fetch (load img (fun _ => 0)) pc n == bytes)
  let mut rest := bytes
  let mut chunks := []
  for w in widths do
    chunks := ((rest.take w).map UInt8.toBitVec) :: chunks
    rest := rest.drop w
  let xs := chunks.reverse
  guard rest.isEmpty
  return xs

def main (args : List String) : IO Unit := do
  let raw := args.head? == some "--windows"
  let [path, spans] := if raw then args.drop 1 else args | throw (IO.userError "expected ELF and span list")
  let file ← IO.FS.readBinFile path
  unless le file 16 2 == some 2 && le file 18 2 == some 62 do
    throw (IO.userError "expected x86-64 ET_EXEC")
  let some img := parse file false | throw (IO.userError "invalid ELF64 load map")
  let input ← IO.FS.lines spans
  for line in input do
    let some (pc :: widths) := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid span list")
    if let some xs := candidate img pc widths then
      if raw then
        IO.println (Lean.toJson (pc, xs.map (·.map BitVec.toNat))).compress
        continue
      let linear := accept pc xs
      if linear || Solver.EndToEnd.LinkedGraph.accept pc xs then
        let bounded := linear || Solver.EndToEnd.LinkedGraph.forwardTable
          (Solver.EndToEnd.LinkedGraph.layout (BitVec.ofNat 64 pc) xs)
        IO.println (Lean.toJson (pc, linear, bounded, xs.map (List.map BitVec.toNat))).compress
      else
        let body := xs.map (List.map UInt8.ofBitVec)
        if let some plan := Solver.EndToEnd.LinkedWrites.propose pc body then
          let stores := Solver.EndToEnd.LinkedWrites.widths plan
          IO.println (Lean.toJson (pc, "writes", stores, xs.map (List.map BitVec.toNat))).compress
