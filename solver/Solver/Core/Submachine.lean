import Solver.Core.Contract

/-! Monotonicity for machines ordered by their step relation.

A proof made for a machine with more steps applies to any machine whose
steps are a subset: every execution of the smaller machine is already an
execution of the larger one. The reachable-state restriction of a machine
is the special case used when a frame proof only needs steps whose source
is reachable from the initial state. -/
namespace Solver.Core

/-- `small` allows only steps allowed by `big`. -/
def StepSubset {P : Platform} (small big : MachineSemantics P) : Prop :=
  ∀ s l t, small.step s l t → big.step s l t

theorem StepSubset.refl {P : Platform} (M : MachineSemantics P) :
    StepSubset M M :=
  fun _ _ _ h => h

theorem StepSubset.trans {P : Platform} {small mid big : MachineSemantics P}
    (h₁ : StepSubset small mid) (h₂ : StepSubset mid big) :
    StepSubset small big :=
  fun s l t h => h₂ s l t (h₁ s l t h)

theorem Steps.of_subset {P : Platform} {small big : MachineSemantics P}
    (h : StepSubset small big) {s₁ : MachineState P} {t : Trace} {s₂}
    (hsteps : Steps small s₁ t s₂) : Steps big s₁ t s₂ := by
  induction hsteps with
  | refl => exact Steps.refl _
  | step hs _ ih => exact Steps.step (h _ _ _ hs) ih

theorem Reachable.of_subset {P : Platform} {small big : MachineSemantics P}
    (h : StepSubset small big) {init s : MachineState P}
    (hr : Reachable small init s) : Reachable big init s := by
  obtain ⟨t, ht⟩ := hr
  exact ⟨t, Steps.of_subset h ht⟩

theorem ContractSatisfied.of_subset {P : Platform} {small big : MachineSemantics P}
    (h : StepSubset small big) {init : MachineState P} {c : Contract P}
    (hsat : ContractSatisfied big init c) : ContractSatisfied small init c where
  initPre := hsat.initPre
  stepGuar s l s' hr step := hsat.stepGuar s l s' (Reachable.of_subset h hr) (h s l s' step)
  reachPost s hr := hsat.reachPost s (Reachable.of_subset h hr)
  traceOk t s steps := hsat.traceOk t s (Steps.of_subset h steps)

/-- The same steps as `M`, but only from states reachable from `init`.
An execution of `M` from `init` never leaves this restriction, and the
restriction never adds a step. -/
def MachineSemantics.reachableRestrict {P : Platform} (M : MachineSemantics P)
    (init : MachineState P) : MachineSemantics P where
  step s l t := Reachable M init s ∧ M.step s l t

theorem MachineSemantics.reachableRestrict_subset {P : Platform}
    (M : MachineSemantics P) (init : MachineState P) :
    StepSubset (M.reachableRestrict init) M :=
  fun _ _ _ h => h.2

theorem Steps.reachableRestrict {P : Platform} {M : MachineSemantics P}
    {init s₁ : MachineState P} (hr : Reachable M init s₁) {t : Trace} {s₂}
    (h : Steps M s₁ t s₂) : Steps (M.reachableRestrict init) s₁ t s₂ := by
  induction h with
  | refl => exact Steps.refl _
  | step hs _ ih =>
      -- `ih` is stated for the successor, whose reachability follows from `hs`.
      have hr' : Reachable M init _ := hr.step hs
      exact Steps.step ⟨hr, hs⟩ (ih hr')

theorem Reachable.reachableRestrict {P : Platform} {M : MachineSemantics P}
    {init s : MachineState P} (hr : Reachable M init s) :
    Reachable (M.reachableRestrict init) init s := by
  obtain ⟨t, ht⟩ := hr
  exact ⟨t, Steps.reachableRestrict (Reachable.refl init) ht⟩

theorem Reachable.reachableRestrict_iff {P : Platform} {M : MachineSemantics P}
    {init s : MachineState P} :
    Reachable (M.reachableRestrict init) init s ↔ Reachable M init s :=
  ⟨Reachable.of_subset (MachineSemantics.reachableRestrict_subset M init),
    Reachable.reachableRestrict⟩

theorem ContractSatisfied.reachableRestrict {P : Platform} {M : MachineSemantics P}
    {init : MachineState P} {c : Contract P}
    (hsat : ContractSatisfied M init c) :
    ContractSatisfied (M.reachableRestrict init) init c :=
  ContractSatisfied.of_subset (MachineSemantics.reachableRestrict_subset M init) hsat

end Solver.Core
