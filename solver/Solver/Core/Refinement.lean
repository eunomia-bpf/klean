/-
  Solver.Core.Refinement — Behavioral forward simulation and refinement composition
  connecting C/LLVM/ISA/Machine layers and abstract views (ADR-006/009).
-/
import Solver.Core.Step

namespace Solver.Core

/-- Project a finite trace through a partial label map (dropping hidden internal labels). -/
def mapTrace (proj : Label → Option Label) : Trace → Trace
  | [] => []
  | l :: ls =>
      match proj l with
      | some l' => l' :: mapTrace proj ls
      | none    => mapTrace proj ls

theorem mapTrace_append (proj : Label → Option Label) (t₁ t₂ : Trace) :
    mapTrace proj (t₁ ++ t₂) = mapTrace proj t₁ ++ mapTrace proj t₂ := by
  induction t₁ with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.cons_append, mapTrace]
      cases proj l <;> simp [ih]

/-- Forward simulation from concrete machine `M₁` to abstract/specification machine `M₂`
    modulo label projection `proj`. -/
structure ForwardSim {P₁ P₂ : Platform}
    (M₁ : MachineSemantics P₁) (M₂ : MachineSemantics P₂)
    (proj : Label → Option Label) where
  rel : MachineState P₁ → MachineState P₂ → Prop
  sim : ∀ s₁ l s₁' s₂, rel s₁ s₂ → M₁.step s₁ l s₁' →
    ∃ s₂', Steps M₂ s₂ (mapTrace proj [l]) s₂' ∧ rel s₁' s₂'

theorem ForwardSim.sound_steps {P₁ P₂ : Platform}
    {M₁ : MachineSemantics P₁} {M₂ : MachineSemantics P₂}
    {proj : Label → Option Label}
    (S : ForwardSim M₁ M₂ proj)
    {s₁ s₁' : MachineState P₁} {t₁ : Trace}
    (hsteps : Steps M₁ s₁ t₁ s₁') :
    ∀ {s₂ : MachineState P₂}, S.rel s₁ s₂ →
      ∃ s₂', Steps M₂ s₂ (mapTrace proj t₁) s₂' ∧ S.rel s₁' s₂' := by
  induction hsteps with
  | refl =>
      intro s₂ hrel
      exact ⟨s₂, Steps.refl s₂, hrel⟩
  | @step sa sb sc l tl h1 _ ih =>
      intro s₂ hrel
      rcases S.sim sa l sb s₂ hrel h1 with ⟨s₂mid, hmid, hrelMid⟩
      rcases ih hrelMid with ⟨s₂', htail, hrel'⟩
      refine ⟨s₂', ?_, hrel'⟩
      have hcat := Steps.trans hmid htail
      have htr : mapTrace proj (l :: tl) = mapTrace proj [l] ++ mapTrace proj tl := by
        simpa using mapTrace_append proj [l] tl
      simpa [htr] using hcat

theorem ForwardSim.sound_safety {P₁ P₂ : Platform}
    {M₁ : MachineSemantics P₁} {M₂ : MachineSemantics P₂}
    {proj : Label → Option Label}
    (S : ForwardSim M₁ M₂ proj)
    {init₁ : MachineState P₁} {init₂ : MachineState P₂}
    {AbsSafe : MachineState P₂ → Prop} {ConcSafe : MachineState P₁ → Prop}
    (hinit : S.rel init₁ init₂)
    (hreflect : ∀ s₁ s₂, S.rel s₁ s₂ → AbsSafe s₂ → ConcSafe s₁)
    (habs : ∀ s₂, Reachable M₂ init₂ s₂ → AbsSafe s₂) :
    ∀ s₁, Reachable M₁ init₁ s₁ → ConcSafe s₁ := by
  intro s₁ ⟨t₁, ht₁⟩
  rcases S.sound_steps ht₁ hinit with ⟨s₂, ht₂, hrel⟩
  exact hreflect s₁ s₂ hrel (habs s₂ ⟨mapTrace proj t₁, ht₂⟩)

/-- Helper: mapTrace distributes over Option.bind label projections. -/
theorem mapTrace_comp (p₁ : Label → Option Label) (p₂ : Label → Option Label) (t : Trace) :
    mapTrace p₂ (mapTrace p₁ t) = mapTrace (fun l => (p₁ l).bind p₂) t := by
  induction t with
  | nil => rfl
  | cons l ls ih =>
      simp only [mapTrace]
      cases hp : p₁ l with
      | none =>
          simp only [Option.bind_none]
          exact ih
      | some l' =>
          simp only [Option.bind_some, mapTrace]
          cases p₂ l' with
          | none => exact ih
          | some l'' => exact congrArg (List.cons l'') ih

/-- Transitive composition of two forward simulations (`M₁ ⪯ M₂ ⪯ M₃`). -/
def ForwardSim.comp {P₁ P₂ P₃ : Platform}
    {M₁ : MachineSemantics P₁} {M₂ : MachineSemantics P₂} {M₃ : MachineSemantics P₃}
    {p₁ : Label → Option Label} {p₂ : Label → Option Label}
    (S₁ : ForwardSim M₁ M₂ p₁) (S₂ : ForwardSim M₂ M₃ p₂) :
    ForwardSim M₁ M₃ (fun l => (p₁ l).bind p₂) where
  rel s₁ s₃ := ∃ s₂, S₁.rel s₁ s₂ ∧ S₂.rel s₂ s₃
  sim s₁ l s₁' s₃ hrel hstep := by
    rcases hrel with ⟨s₂, h₁₂, h₂₃⟩
    rcases S₁.sim s₁ l s₁' s₂ h₁₂ hstep with ⟨s₂', hsteps₂, h₁₂'⟩
    rcases S₂.sound_steps hsteps₂ h₂₃ with ⟨s₃', hsteps₃, h₂₃'⟩
    refine ⟨s₃', ?_, ⟨s₂', h₁₂', h₂₃'⟩⟩
    simpa [mapTrace_comp] using hsteps₃

end Solver.Core
