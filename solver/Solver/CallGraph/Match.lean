import Solver.Core

namespace Solver.CallGraph
open Solver.Core

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}

/-- An input can bundle arguments, an alias-aware region substitution,
entry resources and a frame. Indexing the contract by the entry state lets
postconditions relate returns, resources and costs to their initial values. -/
structure Summary (P : Platform) (Input : Type) where
  contract : Input → MachineState P → Contract P
  rely : Input → MachineState P → Prop

def Summary.Valid {Input : Type} (s : Summary P Input) (M : MachineSemantics P) : Prop :=
  ∀ x init, (s.contract x init).pre init → s.rely x init →
    ContractSatisfied M init (s.contract x init)

/-- The substitution must entail the callee's precondition and interference
requirements. Projection back to the caller must preserve every obligation. -/
structure Instantiates {Actual Formal : Type} (caller : Summary P Actual)
    (callee : Summary P Formal) (subst : Actual → Formal) : Prop where
  entry : ∀ x s, (caller.contract x s).pre s → (callee.contract (subst x) s).pre s
  rely : ∀ x s, caller.rely x s → callee.rely (subst x) s
  post : ∀ x s u, (callee.contract (subst x) s).post u → (caller.contract x s).post u
  step : ∀ x s u v, (callee.contract (subst x) s).guarantee u v →
    (caller.contract x s).guarantee u v
  trace : ∀ x s t, (callee.contract (subst x) s).traceSafe t →
    (caller.contract x s).traceSafe t

theorem instantiate {Actual Formal : Type} {caller : Summary P Actual}
    {callee : Summary P Formal} {subst : Actual → Formal}
    (fits : Instantiates caller callee subst) (impl : callee.Valid M) : caller.Valid M := by
  intro x s pre rely
  have sat := impl (subst x) s (fits.entry x s pre) (fits.rely x s rely)
  exact ⟨pre, fun u l v hr h => fits.step x s u v (sat.stepGuar u l v hr h),
    fun u hr => fits.post x s u (sat.reachPost u hr),
    fun t u h => fits.trace x s t (sat.traceOk t u h)⟩

/-- A caller may use a proved postcondition across two lowering boundaries.
Both the entry relation and reflection of the caller's property are required. -/
theorem compose {Q R : Platform} {N : MachineSemantics Q} {L : MachineSemantics R}
    {p q : Label → Option Label} (first : ForwardSim M N p) (second : ForwardSim N L q)
    {mid last} {c : Contract R} (impl : ContractSatisfied L last c)
    (h₁ : first.rel init mid) (h₂ : second.rel mid last)
    {safe : MachineState P → Prop}
    (reflect : ∀ u v w, first.rel u v → second.rel v w → c.post w → safe u) :
    ∀ u, Reachable M init u → safe u :=
  (first.comp second).sound_safety ⟨mid, h₁, h₂⟩
    (fun u w ⟨v, h, k⟩ => reflect u v w h k) impl.reachPost

end Solver.CallGraph
