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

open Solver.EndToEnd.LinkedGraph X86

/-- Memoize longest paths from the entry. A zero in the map marks a
visit still in progress, so a second visit to that address is a cycle. -/
private def visit (g : Table) (pc : Val) : Nat → StateT (Std.HashMap Val Nat) Option Nat
  | 0 => failure
  | fuel + 1 => do
    if let some r := (← get)[pc]? then
      guard (r > 0)
      return r
    modify (·.insert pc 0)
    let some b := g.lookup pc | failure
    let some a := decodeNode b | failure
    let mut longest := 0
    for dst in a.successors (pc + BitVec.ofNat 64 b.length) do
      longest := max longest (← visit g dst fuel)
    modify (·.insert pc (longest + 1))
    return longest + 1

private def proposeRanks (pc : Val) (g : Table) : Option (List Nat) := do
  let (_, ranks) ← (visit g pc g.length).run {}
  let rs := g.map fun node => ranks.getD node.1 0
  guard (checkRanks pc g rs)
  return rs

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
      let linear := Solver.EndToEnd.LinkedBlock.accept pc xs
      if linear || Solver.EndToEnd.LinkedGraph.accept pc xs then
        let start := BitVec.ofNat 64 pc
        let g := layout start xs
        let forward := linear || forwardTable g
        let ranks := if forward then none else proposeRanks start g
        IO.println (Lean.toJson (pc, linear, forward, ranks, xs.map (List.map BitVec.toNat))).compress
