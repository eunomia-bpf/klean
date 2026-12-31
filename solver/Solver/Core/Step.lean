/-
  Solver.Core.Step — Authoritative small-step transition relation, finite traces,
  reachability, and inductive invariant proof principle (ADR-006/007).
-/
import Solver.Core.State

namespace Solver.Core

/-- Origin of a concrete machine transition step. -/
inductive StepKind where
  | cpuInstruction
  | memoryPropagation
  | deviceTransition
  | dmaTransaction
  | interruptDelivery
  | exceptionEntry
  | translation
  | busCompletion
  | environment
  deriving Repr, DecidableEq

/-- Finite trace of transition labels. -/
abbrev Trace := List Label

/-- Authoritative small-step machine semantics over `MachineState P`. -/
structure MachineSemantics (P : Platform) where
  step : MachineState P → Label → MachineState P → Prop

/-- Reflexive-transitive trace closure of `MachineSemantics.step`. -/
inductive Steps {P : Platform} (M : MachineSemantics P) :
    MachineState P → Trace → MachineState P → Prop where
  | refl (s : MachineState P) : Steps M s [] s
  | step {s₁ s₂ s₃ : MachineState P} {l : Label} {t : Trace} :
      M.step s₁ l s₂ → Steps M s₂ t s₃ → Steps M s₁ (l :: t) s₃

/-- A state `s` is reachable from `init` iff some finite execution trace reaches it. -/
def Reachable {P : Platform} (M : MachineSemantics P)
    (init s : MachineState P) : Prop :=
  ∃ t, Steps M init t s

theorem Steps.single {P : Platform} {M : MachineSemantics P}
    {s₁ s₂ : MachineState P} {l : Label} (h : M.step s₁ l s₂) :
    Steps M s₁ [l] s₂ :=
  Steps.step h (Steps.refl s₂)

theorem Steps.trans {P : Platform} {M : MachineSemantics P}
    {s₁ s₂ s₃ : MachineState P} {t₁ t₂ : Trace}
    (h₁ : Steps M s₁ t₁ s₂) (h₂ : Steps M s₂ t₂ s₃) :
    Steps M s₁ (t₁ ++ t₂) s₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact Steps.step hs (ih h₂)

theorem Reachable.refl {P : Platform} {M : MachineSemantics P}
    (init : MachineState P) : Reachable M init init :=
  ⟨[], Steps.refl init⟩

theorem Reachable.step {P : Platform} {M : MachineSemantics P}
    {init s s' : MachineState P} {l : Label}
    (hr : Reachable M init s) (hs : M.step s l s') :
    Reachable M init s' := by
  rcases hr with ⟨t, ht⟩
  exact ⟨t ++ [l], Steps.trans ht (Steps.single hs)⟩

theorem Steps.invariant_induction {P : Platform} {M : MachineSemantics P}
    {Inv : MachineState P → Prop}
    (hstep : ∀ s l s', Inv s → M.step s l s' → Inv s')
    {s₁ s₂ : MachineState P} {t : Trace}
    (hsteps : Steps M s₁ t s₂) (hinit : Inv s₁) : Inv s₂ := by
  induction hsteps with
  | refl => exact hinit
  | step h1 _ ih => exact ih (hstep _ _ _ hinit h1)

theorem Reachable.invariant_induction {P : Platform} {M : MachineSemantics P}
    {init : MachineState P} {Inv : MachineState P → Prop}
    (hinit : Inv init)
    (hstep : ∀ s l s', Inv s → M.step s l s' → Inv s') :
    ∀ s, Reachable M init s → Inv s := by
  intro s ⟨t, ht⟩
  exact Steps.invariant_induction hstep ht hinit

/-- Reflexive-transitive trace closure for a ghost-instrumented machine. -/
inductive InstSteps {P : Platform} {Ghost : Type}
    (instStep : MachineState P × Ghost → Label → MachineState P × Ghost → Prop) :
    MachineState P × Ghost → Trace → MachineState P × Ghost → Prop where
  | refl (sg : MachineState P × Ghost) : InstSteps instStep sg [] sg
  | step {sg₁ sg₂ sg₃ : MachineState P × Ghost} {l : Label} {t : Trace} :
      instStep sg₁ l sg₂ → InstSteps instStep sg₂ t sg₃ → InstSteps instStep sg₁ (l :: t) sg₃

/-- Ghost erasure (soundness): every instrumented trace erases to a valid concrete trace. -/
theorem GhostErasure.erase_steps {P : Platform} {Ghost : Type}
    {M : MachineSemantics P}
    {instStep : MachineState P × Ghost → Label → MachineState P × Ghost → Prop}
    (he : GhostErasure M.step instStep)
    {s₁ s₂ : MachineState P} {g₁ g₂ : Ghost} {t : Trace}
    (h : InstSteps instStep (s₁, g₁) t (s₂, g₂)) :
    Steps M s₁ t s₂ := by
  generalize hp₁ : (s₁, g₁) = p₁ at h
  generalize hp₂ : (s₂, g₂) = p₂ at h
  induction h generalizing s₁ g₁ s₂ g₂ with
  | refl =>
      cases hp₁
      cases hp₂
      exact Steps.refl s₁
  | @step sg₁ sg₂ sg₃ l tl h1 _ ih =>
      cases hp₁
      cases sg₂ with
      | mk sm gm =>
          exact Steps.step (he.sound s₁ g₁ l sm gm h1) (ih rfl hp₂)

/-- Ghost erasure (completeness): every concrete trace lifts to an instrumented trace,
    guaranteeing ghost state never secretly excludes real hardware behaviors. -/
theorem GhostErasure.lift_steps {P : Platform} {Ghost : Type}
    {M : MachineSemantics P}
    {instStep : MachineState P × Ghost → Label → MachineState P × Ghost → Prop}
    (he : GhostErasure M.step instStep)
    {s₁ s₂ : MachineState P} {t : Trace} (h : Steps M s₁ t s₂) :
    ∀ g₁, ∃ g₂, InstSteps instStep (s₁, g₁) t (s₂, g₂) := by
  induction h with
  | refl s =>
      intro g₁
      exact ⟨g₁, InstSteps.refl (s, g₁)⟩
  | @step sa sb sc l tl h1 _ ih =>
      intro g₁
      rcases he.complete sa g₁ l sb h1 with ⟨gmid, hinst⟩
      rcases ih gmid with ⟨g₂, htail⟩
      exact ⟨g₂, InstSteps.step hinst htail⟩

end Solver.Core
