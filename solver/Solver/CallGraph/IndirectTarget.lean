import Solver.Core
import Solver.Machine.Relocation

namespace Solver.CallGraph
open Solver.Core

/-- Slots are ordered by the field projection at this call site. The initial
values are implementation indices after binding relocations. An empty update
set describes immutable slots. -/
structure Table where
  initial : List Nat
  updates : List Nat
  targets : List Nat

def Table.check (t : Table) : Bool :=
  !t.initial.isEmpty && (t.initial ++ t.updates).all (fun j => decide (j ∈ t.targets))

/-- Keep indexed imports separate from linked addresses. In particular
repeated entries must agree at each position, even for a sparse column. -/
structure LinkedSlot where
  offset : Nat
  pc : Nat
  implementation : Nat

def Table.matches (t : Table) (slots : List LinkedSlot) (read : Nat → Option Nat) : Bool :=
  !slots.isEmpty && slots.map LinkedSlot.implementation == t.initial &&
    slots.all fun s => read s.offset == some s.pc

theorem Table.boundSlot {t : Table} {slots : List LinkedSlot} {read : Nat → Option Nat}
    (ok : t.check = true) (matched : t.matches slots read = true)
    (i : Nat) (s : LinkedSlot) (hit : slots[i]? = some s) :
    read s.offset = some s.pc ∧ t.initial[i]? = some s.implementation ∧
      s.implementation ∈ t.targets := by
  obtain ⟨both, values⟩ := Bool.and_eq_true_iff.mp matched
  have ordered := (Bool.and_eq_true_iff.mp both).2
  have slot : t.initial[i]? = some s.implementation := by
    rw [← beq_iff_eq.mp ordered, List.getElem?_map, hit]
    rfl
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  exact ⟨beq_iff_eq.mp (List.all_eq_true.mp values s (List.mem_of_getElem? hit)), slot,
    of_decide_eq_true (all _ (List.mem_append_left _ (List.mem_of_getElem? slot)))⟩

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P} {t : Table}

/-- Binding obligations cover interference as well as program stores. A
write needs both the ownership token and an allowed replacement value. -/
structure Binding (M : MachineSemantics P) (init : MachineState P) (t : Table)
    (read : MachineState P → Nat → Nat) (owns : MachineState P → Nat → Prop) : Prop where
  start : ∀ i j, t.initial[i]? = some j → read init i = j
  step : ∀ s l u i, Reachable M init s → M.step s l u → i < t.initial.length →
    read u i = read s i ∨ (owns s i ∧ read u i ∈ t.updates)

/-- The selector can change on every step. The target need only be defined
when control actually dispatches, including a load into a saved register. -/
theorem included (ok : t.check = true) {read owns}
    (bound : Binding M init t read owns) {actual : MachineState P → Option Nat}
    (dispatch : ∀ s j, Reachable M init s → actual s = some j →
      ∃ i, i < t.initial.length ∧ read s i = j) :
    ∀ s j, Reachable M init s → actual s = some j → j ∈ t.targets := by
  have subset := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  have inv : ∀ s, Reachable M init s →
      Reachable M init s ∧ ∀ i, i < t.initial.length → read s i ∈ t.targets := by
    apply Reachable.invariant_induction
    · refine ⟨.refl _, fun i h => ?_⟩
      rw [bound.start i _ (List.getElem?_eq_getElem h)]
      exact of_decide_eq_true (subset _ (List.mem_append_left _ (List.getElem_mem h)))
    · rintro s l u ⟨hr, ih⟩ step
      refine ⟨hr.step step, fun i h => ?_⟩
      rcases bound.step s l u i hr step h with same | ⟨_, update⟩
      · rw [same]
        exact ih i h
      exact of_decide_eq_true (subset _ (List.mem_append_right _ update))
  intro s j hr hit
  obtain ⟨i, hi, rfl⟩ := dispatch s j hr hit
  exact (inv s hr).2 i hi

open Solver.Machine.Relocation Solver.Machine.Image

/-- Instantiate the entry obligation for a relocated field. Mapping decoded
bytes to the implementation index remains specific to the image and ABI. -/
theorem relocatedSlot {img out rs fs} (loaded : relocate img rs = some (fs, out))
    {r : Record} (mem : r ∈ rs) (decode : List UInt8 → Option Nat) (j : Nat)
    (bind : ∀ old, window img (fun _ => true) r.site r.kind.width = some old →
      r.kind.fits (value r (number old)) = true →
      decode (r.kind.bytes (number old) (value r (number old))) = some j) :
    (window out (fun _ => true) r.site r.kind.width).bind decode = some j := by
  obtain ⟨old, atEntry, fits, patched⟩ := relocate_record loaded mem
  rw [patched]
  exact bind old atEntry fits

end Solver.CallGraph
