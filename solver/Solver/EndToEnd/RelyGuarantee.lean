import Solver.EndToEnd.Transport

/-! Modular proofs for interleaved executions. A component is a thread, handler,
device or any group of these. It is verified against its own rely relation,
without inspecting the code of the others. Parallel composition needs only that
each guarantee is within every other rely, and composites compose again.
Closure needs one more fact: the composite accounts for every machine step.

`ContractSatisfied` quantifies over all steps of one machine and never consults
`rely`. The obligations here are the local ones from which it follows. -/
namespace Solver.EndToEnd.RelyGuarantee
open Solver.Core

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}

/-- `owns` selects the machine steps the component performs. Neither local
obligation may assume that a state is reachable by the whole system. -/
structure Component (M : MachineSemantics P) (init : MachineState P) where
  inv : MachineState P → Prop
  owns : MachineState P → Label → MachineState P → Prop
  rely : MachineState P → MachineState P → Prop
  guarantee : MachineState P → MachineState P → Prop
  start : inv init
  local_step : ∀ s l t, inv s → M.step s l t → owns s l t → guarantee s t ∧ inv t
  stable : ∀ s t, inv s → rely s t → inv t

/-- Noninterference between distinct members. The guarantor's invariant is
available, so a guarantee need only be tolerated from states it can act in. -/
def Compatible {ι : Type} (C : ι → Component M init) : Prop :=
  ∀ i j, i ≠ j → ∀ s t, (C i).inv s → (C j).inv s → (C j).guarantee s t → (C i).rely s t

/-- The members may be infinitely many. A step claimed by several members
must satisfy the obligations of each claimant; one of them is used. -/
def par {ι : Type} (C : ι → Component M init) (compatible : Compatible C) :
    Component M init where
  inv s := ∀ i, (C i).inv s
  owns s l t := ∃ i, (C i).owns s l t
  rely s t := ∀ i, (C i).rely s t
  guarantee s t := ∃ i, (C i).guarantee s t
  start i := (C i).start
  local_step s l t held step mine := by
    obtain ⟨j, own⟩ := mine
    have done := (C j).local_step s l t (held j) step own
    refine ⟨⟨j, done.1⟩, fun i => ?_⟩
    by_cases same : i = j
    · exact same ▸ done.2
    exact (C i).stable s t (held i) (compatible i j same s t (held i) (held j) done.1)
  stable s t held rely i := (C i).stable s t (held i) (rely i)

/-- Every step taken from a reachable state belongs to the component.
This is where an omitted handler, device or hardware agent would surface. -/
def Closed (C : Component M init) : Prop :=
  ∀ s l t, Reachable M init s → C.inv s → M.step s l t → C.owns s l t

namespace Component
variable (C : Component M init)

theorem reachable (closed : Closed C) : ∀ s, Reachable M init s → C.inv s := by
  intro s reach
  suffices both : ∀ t, Reachable M init t → Reachable M init t ∧ C.inv t from
    (both s reach).2
  apply Reachable.invariant_induction
  · exact ⟨.refl _, C.start⟩
  rintro a l b ⟨hr, held⟩ step
  exact ⟨hr.step step, (C.local_step a l b held step (closed a l b hr held step)).2⟩

/-- The whole-system contract of a closed component. Its precondition names
the initial state, and it imposes no obligation on traces. -/
def contract : Contract P where
  pre s := s = init
  post := C.inv
  rely := C.rely
  guarantee := C.guarantee
  traceSafe _ := True

theorem satisfied (closed : Closed C) : ContractSatisfied M init C.contract where
  initPre := rfl
  stepGuar s l t reach step :=
    have held := C.reachable closed s reach
    (C.local_step s l t held step (closed s l t reach held step)).1
  reachPost := C.reachable closed
  traceOk _ _ _ := trivial

/-- Reuse a proof about a projected machine on the concrete one. Steps that
the projection cannot express must be covered by another proof. -/
def pullback {Q : Platform} {N : MachineSemantics Q} (f : MachineState P → MachineState Q)
    (preserves : PreservesSteps f M N) (C : Component N (f init)) : Component M init where
  inv s := C.inv (f s)
  owns s l t := C.owns (f s) l (f t)
  rely s t := C.rely (f s) (f t)
  guarantee s t := C.guarantee (f s) (f t)
  start := C.start
  local_step _ _ _ held step own := C.local_step _ _ _ held (preserves step) own
  stable _ _ := C.stable _ _

end Component

/-- Close a family directly. The only global premises are pairwise
compatibility and an owner for every reachable step. -/
theorem family_satisfied {ι : Type} (C : ι → Component M init) (compatible : Compatible C)
    (covered : ∀ s l t, Reachable M init s → (∀ i, (C i).inv s) → M.step s l t →
      ∃ i, (C i).owns s l t) :
    ContractSatisfied M init (par C compatible).contract :=
  (par C compatible).satisfied covered

/-- Remove a software premise from a conditional result. -/
theorem discharge_family {ι : Type} (C : ι → Component M init) (compatible : Compatible C)
    (covered : ∀ s l t, Reachable M init s → (∀ i, (C i).inv s) → M.step s l t →
      ∃ i, (C i).owns s l t)
    {name : String} {rest : List Assumption} {goal : Prop}
    (proof : AllAssumptionsHold
      (requiresContract M init name (par C compatible).contract :: rest) → goal) :
    AllAssumptionsHold rest → goal :=
  discharge (name := name) proof (family_satisfied C compatible covered)

end Solver.EndToEnd.RelyGuarantee
