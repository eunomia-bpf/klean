import Solver.Core
import Solver.EndToEnd.Semantic

/-! Machine-level replay. A graph receipt alone supplies neither a simulation
nor an implementation proof for a contract. -/
namespace Solver.EndToEnd
open Solver.Core

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}

/-- The binder fixes the exact implementation, initial state and contract. -/
def requiresContract (M : MachineSemantics P) (init : MachineState P)
    (name : String) (c : Contract P) : Assumption :=
  ⟨name, .softwareContract, ContractSatisfied M init c⟩

theorem discharge {name : String} {c : Contract P} {rest : List Assumption}
    {goal : Prop}
    (proof : AllAssumptionsHold (requiresContract M init name c :: rest) → goal)
    (implementation : ContractSatisfied M init c) :
    AllAssumptionsHold rest → goal :=
  contract_discharge_sound (name := name) proof implementation

private theorem splitLedger {deps rest : List Assumption}
    (h : AllAssumptionsHold (deps ++ rest)) :
    AllAssumptionsHold deps ∧ AllAssumptionsHold rest := by
  induction deps with
  | nil => exact ⟨trivial, h⟩
  | cons a tail ih =>
    obtain ⟨left, right⟩ := ih h.2
    exact ⟨⟨h.1, left⟩, right⟩

/-- Inline a callee proof under its own residual assumptions. Its dependencies
survive even when the caller needs no other contracts. -/
theorem dischargeWith {name : String} {c : Contract P} {deps rest : List Assumption}
    {goal : Prop}
    (caller : AllAssumptionsHold (requiresContract M init name c :: rest) → goal)
    (callee : AllAssumptionsHold deps → ContractSatisfied M init c)
    (h : AllAssumptionsHold (deps ++ rest)) : goal := by
  have split := splitLedger h
  exact discharge caller (callee split.1) split.2

/-- Refine two distinct obligations on a shared execution. Neither proof
may use the other's conclusion in place of its own residual premises. -/
theorem dischargePairWith {first second : String} {a b : Contract P}
    {left right rest : List Assumption} {goal : Prop}
    (caller : AllAssumptionsHold (requiresContract M init first a ::
      requiresContract M init second b :: rest) → goal)
    (ha : AllAssumptionsHold left → ContractSatisfied M init a)
    (hb : AllAssumptionsHold right → ContractSatisfied M init b)
    (h : AllAssumptionsHold (left ++ (right ++ rest))) : goal := by
  obtain ⟨hl, hr⟩ := splitLedger h
  exact dischargeWith (name := second) (discharge (name := first) caller (ha hl)) hb hr

/-- Exhaustion fails, even if the frontier appears safe. A successful replay
therefore gives an inductive set, with no bound on concrete execution length. -/
def replay {α : Type} (next : α → List α) (safe : α → Bool) : Nat → α → Bool
  | 0, _ => false
  | n + 1, a => safe a && (next a).all (replay next safe n)

structure Projection (M : MachineSemantics P) (init : MachineState P)
    (α : Type) (residual : List Assumption) where
  read : MachineState P → α
  start : α
  next : α → List α
  initial : AllAssumptionsHold residual → read init = start
  frame : AllAssumptionsHold residual → ∀ s l t, Reachable M init s → M.step s l t →
    read t = read s ∨ read t ∈ next (read s)

namespace Projection
variable {α : Type} {r : List Assumption} (p : Projection M init α r)

def view (h : AllAssumptionsHold r) : View M where
  AbsState := α
  represents a s := Reachable M init s ∧ p.read s = a
  transfer a _ b := b = a ∨ b ∈ p.next a
  sim a s l t rep step := by
    obtain ⟨hr, rfl⟩ := rep
    exact ⟨p.read t, p.frame h s l t hr step, hr.step step, rfl⟩

theorem sound (safe : α → Bool) (h : AllAssumptionsHold r) (n : Nat)
    (ok : replay p.next safe n p.start = true) (_ : AllAssumptionsHold r) :
    ∃ inv : (p.view h).AbsState → Prop, inv p.start ∧
      (∀ a l b, inv a → (p.view h).transfer a l b → inv b) ∧
      (∀ a s, inv a → (p.view h).represents a s → safe (p.read s) = true) := by
  refine ⟨fun a => ∃ k, replay p.next safe k a = true, ⟨n, ok⟩, ?_, ?_⟩
  · intro a _ b ha step
    rcases step with eq | mem
    · exact eq.symm ▸ ha
    obtain ⟨_|k, hk⟩ := ha
    · contradiction
    exact ⟨k, List.all_eq_true.mp (Bool.and_eq_true_iff.mp hk).2 b mem⟩
  · rintro a s ⟨_|k, hk⟩ rep
    · contradiction
    rw [rep.2]
    exact (Bool.and_eq_true_iff.mp hk).1

/-- Both proof obligations use the same frame and residual ledger. -/
theorem compose (left right : α → Bool) (n : Nat)
    (hl : replay p.next left n p.start = true)
    (hr : replay p.next right n p.start = true) (h : AllAssumptionsHold r) :
    ∀ s, Reachable M init s → left (p.read s) = true ∧ right (p.read s) = true :=
  semantic_certificate_compose (V₁ := p.view h) (V₂ := p.view h)
    (a₁ := p.start) (a₂ := p.start)
    (fun k => replay p.next left k p.start) (fun k => replay p.next right k p.start)
    (p.sound left h) (p.sound right h) hl hr
    ⟨Reachable.refl init, p.initial h⟩ ⟨Reachable.refl init, p.initial h⟩ h h

end Projection

/-- Keep the original slot identities, including duplicate names. -/
def TcbLedger.exceptSlots (l : TcbLedger) (ids : List Nat) : List Assumption :=
  ((List.range l.slots.size).filter (fun j => !ids.contains j)).filterMap l.lookup

/-- The closure check still runs against every dependency. Each removed
slot requires a refinement of that exact contract on this execution. -/
theorem checkClosure_dischargeAll {l : TcbLedger} {cs : List (Certificate M init l.slots)}
    {ids : List Nat} (checked : checkClosure l cs = true)
    (proofs : ∀ i ∈ ids, ∃ name c, l.lookup i = some (requiresContract M init name c) ∧
      ContractSatisfied M init c)
    (rest : AllAssumptionsHold (l.exceptSlots ids)) :
    ∀ s, Reachable M init s → ∀ cert ∈ cs, cert.safe s := by
  apply checkClosure_sound checked
  suffices restore : ∀ xs : List Nat,
      AllAssumptionsHold ((xs.filter (fun j => !ids.contains j)).filterMap l.lookup) →
      AllAssumptionsHold (xs.filterMap l.lookup) from
    restore _ rest
  intro xs
  induction xs with
  | nil => exact id
  | cons j xs ih =>
    by_cases mem : j ∈ ids
    · obtain ⟨name, c, slot, sat⟩ := proofs j mem
      simp only [List.filter_cons, List.contains_iff_mem.mpr mem, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, slot]
      exact discharge (name := name) (fun h => ⟨h.1, ih h.2⟩) sat
    · simp [mem, List.filterMap_cons]
      cases l.lookup j with
      | none => exact ih
      | some a => exact fun tail => ⟨tail.1, ih tail.2⟩

def TcbLedger.exceptSlot (l : TcbLedger) (i : Nat) : List Assumption :=
  l.exceptSlots [i]

theorem checkClosure_discharge {l : TcbLedger} {cs : List (Certificate M init l.slots)}
    {i : Nat} {name : String} {c : Contract P}
    (checked : checkClosure l cs = true)
    (slot : l.lookup i = some (requiresContract M init name c))
    (sat : ContractSatisfied M init c)
    (rest : AllAssumptionsHold (l.exceptSlot i)) :
    ∀ s, Reachable M init s → ∀ cert ∈ cs, cert.safe s := by
  apply checkClosure_dischargeAll (ids := [i]) checked _ rest
  intro j mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨name, c, slot, sat⟩

end Solver.EndToEnd
