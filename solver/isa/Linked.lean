import Solver.EndToEnd.LinkedBound
import Lean
import Std.Data.HashMap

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

/-- Untrusted rank proposal: one more than the highest successor rank. Nodes
on a cycle, or leading into one, keep rank zero. -/
private def proposeRanks (g : Solver.EndToEnd.LinkedGraph.Table) : List Nat := Id.run do
  let nodes := g.toArray.map fun (pc, b) => (pc.toNat,
    match Solver.EndToEnd.LinkedGraph.decodeNode b with
    | none => []
    | some a => (a.successors (pc + BitVec.ofNat 64 b.length)).map BitVec.toNat)
  let mut ranks : Std.HashMap Nat Nat := {}
  for _ in nodes do
    let mut changed := false
    -- Reverse layout order settles every forward edge in one pass.
    for (pc, next) in nodes.reverse do
      if !ranks.contains pc && next.all ranks.contains then
        ranks := ranks.insert pc (1 + next.foldl (fun n t => max n (ranks.getD t 0)) 0)
        changed := true
    unless changed do break
  return g.map fun node => ranks.getD node.1.toNat 0

def main (args : List String) : IO Unit := do
  let [path, spans] := args | throw (IO.userError "expected ELF and span list")
  let file ← IO.FS.readBinFile path
  unless le file 16 2 == some 2 && le file 18 2 == some 62 do
    throw (IO.userError "expected x86-64 ET_EXEC")
  let some img := parse file false | throw (IO.userError "invalid ELF64 load map")
  let input ← IO.FS.lines spans
  for line in input do
    let some (pc :: widths) := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid span list")
    if let some xs := candidate img pc widths then
      let linear := accept pc xs
      if linear || Solver.EndToEnd.LinkedGraph.accept pc xs then
        let entry : BitVec 64 := BitVec.ofNat 64 pc
        let g := Solver.EndToEnd.LinkedGraph.layout entry xs
        -- An empty certificate selects the linear or forward-layout proof.
        let bound : Option (List Nat) :=
          if linear || Solver.EndToEnd.LinkedGraph.forwardTable g then some []
          else
            let ranks := proposeRanks g
            if Solver.EndToEnd.LinkedGraph.ranked entry xs ranks then some ranks else none
        IO.println (Lean.toJson (pc, linear, bound, xs.map (List.map BitVec.toNat))).compress
