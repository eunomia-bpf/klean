import Solver.Core.View

/-! Total correctness for a relation, in particular the label erasure of
`MachineSemantics.step`. A dead end succeeds only if the goal already holds.
There is no fairness premise, fuel parameter or choice of a preferred path. -/
namespace Solver.Core

def MachineSemantics.edge {P : Platform} (M : MachineSemantics P)
    (s t : MachineState P) : Prop := ∃ l, M.step s l t

variable {S : Type} {step : S → S → Prop} {P Q : S → Prop} {s : S}

inductive MustReach (step : S → S → Prop) (Q : S → Prop) : S → Prop where
  | done {s : S} (post : Q s) : MustReach step Q s
  | next {s : S} (progress : ∃ t, step s t)
      (succ : ∀ t, step s t → MustReach step Q t) : MustReach step Q s

/-- A nonempty segment, even when its initial state satisfies the goal. -/
def MustReach₁ (step : S → S → Prop) (Q : S → Prop) (s : S) : Prop :=
  (∃ t, step s t) ∧ ∀ t, step s t → MustReach step Q t

theorem MustReach.of_step (h : MustReach₁ step Q s) : MustReach step Q s :=
  .next h.1 h.2

theorem MustReach.bind (h : MustReach step P s)
    (k : ∀ t, P t → MustReach step Q t) : MustReach step Q s := by
  induction h with
  | done post => exact k _ post
  | next progress _ ih => exact .next progress ih

theorem MustReach.mono (h : MustReach step P s)
    (entails : ∀ t, P t → Q t) : MustReach step Q s :=
  h.bind fun t ht => .done (entails t ht)

/-- One block can contain many machine steps. -/
structure BlockSpec (step : S → S → Prop) (pre post : S → Prop) : Prop where
  run : ∀ s, pre s → MustReach₁ step post s

/-- The cutpoint index may carry logical parameters, e.g. a buffer offset.
Only transitions between cutpoints have to decrease the rank. -/
structure CutpointSim {I R : Type} (step : S → S → Prop) (inv : I → S → Prop)
    (post : S → Prop) (rank : I → R) (lt : R → R → Prop) : Prop where
  wf : WellFounded lt
  block : ∀ i, BlockSpec step (inv i)
    (fun t => post t ∨ ∃ j, inv j t ∧ lt (rank j) (rank i))

theorem CutpointSim.total {I R : Type} {inv : I → S → Prop} {rank : I → R}
    {lt : R → R → Prop} (sim : CutpointSim step inv Q rank lt)
    {i : I} (start : inv i s) : MustReach step Q s := by
  induction i using WellFounded.induction (InvImage.wf rank sim.wf) generalizing s with
  | _ i lower =>
    apply (MustReach.of_step ((sim.block i).run s start)).bind
    rintro t (ok | ⟨j, next, dec⟩)
    · exact .done ok
    · exact lower j dec next

end Solver.Core
