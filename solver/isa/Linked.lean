import Solver.EndToEnd.Prologue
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
  let [path, spans] := args | throw (IO.userError "expected ELF and span list")
  let file ← IO.FS.readBinFile path
  unless le file 16 2 == some 2 && le file 18 2 == some 62 do
    throw (IO.userError "expected x86-64 ET_EXEC")
  let some img := parse file false | throw (IO.userError "invalid ELF64 load map")
  let input ← IO.FS.lines spans
  for line in input do
    let fields := line.splitOn " "
    let frame := fields.head? == some "entry"
    let some (pc :: widths) := (if frame then fields.drop 1 else fields).mapM String.toNat?
      | throw (IO.userError "invalid span list")
    if let some xs := candidate img pc widths then
      let chunks := xs.map (List.map BitVec.toNat)
      if frame then
        if let some r := Solver.EndToEnd.Prologue.scan (BitVec.ofNat 64 pc) xs then
          if Solver.EndToEnd.Prologue.accept pc xs r then
            IO.println (Lean.Json.arr #[Lean.toJson pc, Lean.toJson chunks, Lean.toJson r.depth,
              Lean.toJson r.target.toNat, Lean.toJson r.resume.toNat]).compress
      else if accept pc xs then
        IO.println (Lean.toJson (pc, chunks)).compress
