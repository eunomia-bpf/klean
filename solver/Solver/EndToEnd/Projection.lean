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

/-- Inline a callee proof under its own residual assumptions. Its dependencies
survive even when the caller needs no other contracts. -/
theorem dischargeWith {name : String} {c : Contract P} {deps rest : List Assumption}
    {goal : Prop}
    (caller : AllAssumptionsHold (requiresContract M init name c :: rest) → goal)
    (callee : AllAssumptionsHold deps → ContractSatisfied M init c)
    (h : AllAssumptionsHold (deps ++ rest)) : goal := by
  have split : AllAssumptionsHold deps ∧ AllAssumptionsHold rest := by
    clear callee
    induction deps with
    | nil => exact ⟨trivial, h⟩
    | cons a tail ih =>
      obtain ⟨left, right⟩ := ih h.2
      exact ⟨⟨h.1, left⟩, right⟩
  exact discharge caller (callee split.1) split.2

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

/-- Remove just one index from the premise list. Identically named contracts
in other slots, device assumptions and duplicate uses remain well defined. -/
def TcbLedger.exceptSlot (l : TcbLedger) (i : Nat) : List Assumption :=
  ((List.range l.slots.size).filter (· != i)).filterMap l.lookup

/-- The reflected closure still checks every dependency against the original
slots. Only its semantic premises may shrink, and only for the exact proof. -/
theorem checkClosure_discharge {l : TcbLedger} {cs : List (Certificate M init l.slots)}
    {i : Nat} {name : String} {c : Contract P}
    (checked : checkClosure l cs = true)
    (slot : l.lookup i = some (requiresContract M init name c))
    (sat : ContractSatisfied M init c)
    (rest : AllAssumptionsHold (l.exceptSlot i)) :
    ∀ s, Reachable M init s → ∀ cert ∈ cs, cert.safe s := by
  refine discharge (name := name) ?_ sat rest
  intro h
  apply checkClosure_sound checked
  suffices restore : ∀ xs : List Nat,
      AllAssumptionsHold ((xs.filter (· != i)).filterMap l.lookup) →
      AllAssumptionsHold (xs.filterMap l.lookup) from
    restore _ h.2
  intro xs
  induction xs with
  | nil => exact id
  | cons j xs ih =>
    by_cases eq : j = i
    · subst j
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.filterMap_cons, slot]
      exact fun tail => ⟨h.1, ih tail⟩
    · simp [eq, List.filterMap_cons]
      cases l.lookup j with
      | none => exact ih
      | some a => exact fun tail => ⟨tail.1, ih tail.2⟩

end Solver.EndToEnd
