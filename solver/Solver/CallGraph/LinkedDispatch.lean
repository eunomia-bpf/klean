import Solver.CallGraph.ReadOnly
import Solver.EndToEnd.LinkedPointer

/-! Bind ordered SSA imports to absolute pointers in a fixed-address ELF image.
Graph keys are entry addresses. The selector may change between loads. -/
namespace Solver.CallGraph.LinkedDispatch

open Solver.Core Solver.EndToEnd.LinkedBlock Solver.EndToEnd.LinkedPointer
open Klean.Llvm
open Klean.Llvm.Effect (Frame resume)

/-- Check the physical slot and its destination together, retaining duplicates.
The slot projection can also select a field from each record of an array. -/
def matchesImport (program : ReadOnly.Image) (caller : Nat) (call : Call)
    (slot : Nat → Nat) (rows : List Solver.EndToEnd.LinkedPointer.Row) : Bool :=
  rows.map (fun r => (r.slot, r.pc)) ==
    (ReadOnly.choices program caller call).mapIdx (fun k pc => (slot k, pc))

variable {program : ReadOnly.Image} {caller : Nat} {call : Call} {g : Graph}
  {slot : Nat → Nat} {rows : List Solver.EndToEnd.LinkedPointer.Row}
  {file : Solver.Binary.Artifact.File} {img : Solver.Machine.Image.Image}
  {p : Platform} {M : MachineSemantics (platform p)} {init u : State p}

/-- Any stable execution from the loaded store suffices. In particular the
stability contract can be for a different slot from the one now selected. -/
theorem loadAt {prior : X86.Mem} {entry pc : Nat}
    (receipts : ∀ r ∈ rows, Receipt file img r)
    (ordered : matchesImport program caller call slot rows = true)
    (loaded : init.memory = mirror (store img prior))
    (stableRun : ContractSatisfied M init (stable p entry pc))
    (reach : Reachable M init u) {k : Nat} (lt : k < rows.length) :
    (ReadOnly.choices program caller call)[k]? = some ((pointer (slot k)).load u.memory 0) := by
  have pairs := beq_iff_eq.mp ordered
  have pair := congrArg (fun xs => xs[k]?) pairs
  simp only [List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some,
    List.getElem?_mapIdx] at pair
  cases hit : (ReadOnly.choices program caller call)[k]? with
  | none => simp [hit] at pair
  | some j =>
    simp only [hit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at pair
    have initial := ((receipts rows[k] (List.getElem_mem lt)).2 prior).2.1
    rw [pair.1, pair.2, ← loaded] at initial
    have kept := stable_of_frame (M := M) (Reachable M init) (.refl _) initial
      (fun s l t hr step => ⟨hr.step step, stableRun.stepGuar s l t hr step⟩)
    exact congrArg some (kept.reachPost u reach).symm

/-- A concrete load selects both the exact import and a write-free SCC row. -/
structure Resolved (program : ReadOnly.Image) (g : Graph) (caller : Nat)
    (call : Call) (k j : Nat) : Prop where
  selected : (ReadOnly.choices program caller call)[k]? = some j
  external : (scalarCall call).isSome = false
  callee : ∃ b target, program.lookup j = some b ∧ g.lookup j = some target ∧
    .write ∉ target.effects

theorem resolve {prior : X86.Mem} {entry pc : Nat} {r : Solver.CallGraph.Row} {name}
    (graph : check g = true) (row : g.lookup caller = some r) (quiet : .write ∉ r.effects)
    (external : (scalarCall call).isSome = false)
    (site : ReadOnly.accepts program caller r ⟨name, .call call⟩ = true)
    (receipts : ∀ r ∈ rows, Receipt file img r)
    (ordered : matchesImport program caller call slot rows = true)
    (loaded : init.memory = mirror (store img prior))
    (stableRun : ContractSatisfied M init (stable p entry pc))
    (reach : Reachable M init u) {k : Nat} (lt : k < rows.length) :
    Resolved program g caller call k ((pointer (slot k)).load u.memory 0) := by
  have hit := loadAt receipts ordered loaded stableRun reach lt
  exact ⟨hit, external, (ReadOnly.resolveCall graph row quiet external site).2 _
    (List.mem_of_getElem? hit)⟩

/-- The loaded address enables an SSA invocation with the caller continuation
saved. The same callee has a write-exclusion contract from a fresh stack.
This relates dispatch keys only. It assumes no equivalence of function bodies. -/
theorem Resolved.invoke {k j : Nat} (resolved : Resolved program g caller call k j)
    (verified : ReadOnly.Verified program)
    {d : Solver.Machine.DeviceSpec} {c : CpuId} {s : ReadOnly.State p d}
    {f : Frame} {name rest} (current : (s.cpus c).arch.2.current = caller)
    (pc : (s.cpus c).control = .running f)
    (next : f.block.body = ⟨name, .call call⟩ :: rest)
    (bind : Klean.Llvm.Effect.Hardware.Binding) (args : List Word) (rt after : Rt) :
    ∃ x, ReadOnly.Transfer program c s .tau (ReadOnly.switch s c
      ⟨j, (caller, resume f rest after) :: (s.cpus c).arch.2.saved⟩ x) ∧
      ContractSatisfied (ReadOnly.machine program p d bind c) (ReadOnly.switch s c ⟨j, []⟩ x)
        (ReadOnly.contract program p d bind c) := by
  obtain ⟨b, _, found, _⟩ := resolved.callee
  obtain ⟨x, entry, sat⟩ := verified j b found p d bind c s args rt
  refine ⟨x, ?_, sat⟩
  rw [← current]
  exact .invoke after pc next resolved.external (current.symm ▸ List.mem_of_getElem? resolved.selected)
    found entry

end Solver.CallGraph.LinkedDispatch
