import Solver.EndToEnd.LinkedWrites
import Solver.EndToEnd.LinkedRange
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

open Solver.EndToEnd.LinkedGraph Solver.EndToEnd.LinkedRange X86 in
/-- Visit both arms of every branch from entry. Zero in the cache marks a
pending visit, so a back edge rejects the proposal. Shared tails are ranked once. -/
private def visit (e : Extent) (spans : Std.HashMap Val Bytes)
    (pc : Val) (cache : Std.HashMap Val Nat) : Nat → Option (Std.HashMap Val Nat)
  | 0 => none
  | fuel + 1 => do
    if let some n := cache[pc]? then
      guard (n != 0)
      return cache
    let b ← spans[pc]?
    let a ← decodeNode b
    let next := pc + BitVec.ofNat 64 b.length
    let targets : List Val := match a with
      | .branch _ d => [next, next + d]
      | .scalar _ => if a.done then (internal e next a).toList else [next]
    let mut seen := cache.insert pc 0
    let mut height := 0
    for dst in targets do
      seen ← visit e spans dst seen fuel
      height := max height (seen.getD dst 0)
    return seen.insert pc (height + 1)

open Solver.EndToEnd.LinkedGraph Solver.EndToEnd.LinkedRange in
private def rangeRanks (pc : Nat) (xs : Block) : Option (List Nat) := do
  let start := BitVec.ofNat 64 pc
  let e : Extent := ⟨pc, xs.flatten.length⟩
  let g := layout start xs
  let cache ← visit e (Std.HashMap.ofList g) start {} g.length
  let ns := g.map fun (addr, _) => cache.getD addr 0
  let r := ranks g ns
  guard (acceptRanked pc xs r && hasJump e g && checkRanks e g r)
  return ns

def main (args : List String) : IO Unit := do
  let [path, spans] := args | throw (IO.userError "expected ELF and span list")
  let file ← IO.FS.readBinFile path
  unless le file 16 2 == some 2 && le file 18 2 == some 62 do
    throw (IO.userError "expected x86-64 ET_EXEC")
  let some img := parse file false | throw (IO.userError "invalid ELF64 load map")
  let input ← IO.FS.lines spans
  for line in input do
    let fields := line.splitOn " "
    let source := fields.head? == some "source"
    let landing := fields.head? == some "landing"
    let whole := fields.head? == some "range"
    let some (pc :: widths) := (if whole || source || landing then fields.tail else fields).mapM String.toNat?
      | throw (IO.userError "invalid span list")
    if let some xs := candidate img pc widths then
      if source || landing then
        let body := xs.map (List.map UInt8.ofBitVec)
        let ok := if source then (Solver.Binary.lift (Solver.Binary.layout pc body)).isSome
          else (Solver.Binary.decode body.flatten).isSome
        if ok then
          IO.println (Lean.toJson (pc, fields.head!, widths.sum, body.map (List.map UInt8.toNat))).compress
        continue
      if whole then
        if let some ranks := rangeRanks pc xs then
          IO.println (Lean.toJson (pc, "range", ranks, xs.map (List.map BitVec.toNat))).compress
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
