/-
  Solver.Core.View — Unified Sound View interface, reflective certificate soundness,
  one-time frame/localization lifting (`frame_lift`), and semantic product composition
  (`View.product`) replacing disconnected boolean conjunctions (ADR-006/009).
-/
import Solver.Core.Step

namespace Solver.Core

/-- A sound abstract view over an authoritative `MachineSemantics P`.
    Specialized checkers (Flow, Value/Memory, Protocol/Ownership, ISA) implement
    this interface so all certificates compose on the exact same machine executions. -/
structure View {P : Platform} (M : MachineSemantics P) where
  AbsState   : Type
  represents : AbsState → MachineState P → Prop
  transfer   : AbsState → Label → AbsState → Prop
  sim        : ∀ a s l s', represents a s → M.step s l s' →
    ∃ a', transfer a l a' ∧ represents a' s'

theorem View.sound_steps {P : Platform} {M : MachineSemantics P}
    (V : View M) {Inv : V.AbsState → Prop}
    (hpres : ∀ a l a', Inv a → V.transfer a l a' → Inv a')
    {s₁ s₂ : MachineState P} {t : Trace} (hsteps : Steps M s₁ t s₂) :
    ∀ {a₁ : V.AbsState}, Inv a₁ → V.represents a₁ s₁ →
      ∃ a₂, Inv a₂ ∧ V.represents a₂ s₂ := by
  induction hsteps with
  | refl =>
      intro a₁ hinv hrep
      exact ⟨a₁, hinv, hrep⟩
  | step h1 _ ih =>
      intro a₁ hinv hrep
      rcases V.sim a₁ _ _ _ hrep h1 with ⟨amid, htr, hrepmid⟩
      exact ih (hpres a₁ _ amid hinv htr) hrepmid

/-- Every invariant preserved by a sound `View` transfers to all reachable concrete states. -/
theorem View.sound_reachable {P : Platform} {M : MachineSemantics P}
    (V : View M) {init : MachineState P} {a₀ : V.AbsState}
    {Inv : V.AbsState → Prop} {Safe : MachineState P → Prop}
    (hrep0 : V.represents a₀ init)
    (hinv0 : Inv a₀)
    (hpres : ∀ a l a', Inv a → V.transfer a l a' → Inv a')
    (hsafe : ∀ a s, Inv a → V.represents a s → Safe s) :
    ∀ s, Reachable M init s → Safe s := by
  intro s ⟨t, ht⟩
  rcases V.sound_steps hpres ht hinv0 hrep0 with ⟨a, hinv, hrep⟩
  exact hsafe a s hinv hrep

/-- Reflective certificate soundness: an external solver supplies a compact certificate `c`,
    and a total Lean checker `check c = true` implies machine-level safety on `Reachable M init`. -/
theorem View.sound_certificate {P : Platform} {M : MachineSemantics P} {Cert : Type}
    (V : View M) (check : Cert → Bool)
    {init : MachineState P} {a₀ : V.AbsState} {Safe : MachineState P → Prop}
    (hsound : ∀ c, check c = true →
      ∃ Inv : V.AbsState → Prop,
        Inv a₀ ∧
        (∀ a l a', Inv a → V.transfer a l a' → Inv a') ∧
        (∀ a s, Inv a → V.represents a s → Safe s))
    {c : Cert} (hc : check c = true) (hrep0 : V.represents a₀ init) :
    ∀ s, Reachable M init s → Safe s := by
  rcases hsound c hc with ⟨Inv, hinv0, hpres, hsafe⟩
  exact V.sound_reachable hrep0 hinv0 hpres hsafe

/-- Generic Frame / Localization View: if a local projection `proj : MachineState P → LocalState`
    is preserved by all unrelated hardware/concurrency steps (non-interference) and otherwise
    follows `localStep`, local safety lifts directly to full `MachineState P` safety without
    unfolding APIC, MMU, DMA, or other CPUs. -/
def View.frameLift {P : Platform} (M : MachineSemantics P)
    {LocalState : Type}
    (proj : MachineState P → LocalState)
    (localStep : LocalState → Label → LocalState → Prop)
    (hframe : ∀ s l s', M.step s l s' → proj s' = proj s ∨ localStep (proj s) l (proj s')) :
    View M where
  AbsState := LocalState
  represents a s := proj s = a
  transfer a l a' := a' = a ∨ localStep a l a'
  sim a s l s' hrep hstep := by
    subst hrep
    rcases hframe s l s' hstep with heq | hloc
    · exact ⟨proj s', Or.inl heq, rfl⟩
    · exact ⟨proj s', Or.inr hloc, rfl⟩

theorem View.frameLift_sound {P : Platform} {M : MachineSemantics P}
    {LocalState : Type}
    (proj : MachineState P → LocalState)
    (localStep : LocalState → Label → LocalState → Prop)
    (hframe : ∀ s l s', M.step s l s' → proj s' = proj s ∨ localStep (proj s) l (proj s'))
    {init : MachineState P} {Inv : LocalState → Prop}
    (hinit : Inv (proj init))
    (hloc : ∀ a l a', Inv a → localStep a l a' → Inv a') :
    ∀ s, Reachable M init s → Inv (proj s) := by
  let V := View.frameLift M proj localStep hframe
  refine V.sound_reachable (a₀ := proj init) (Inv := Inv) rfl hinit ?_ ?_
  · intro a l a' hinv htr
    rcases htr with rfl | hstep
    · exact hinv
    · exact hloc a l a' hinv hstep
  · intro a s hinv hrep
    rw [hrep]
    exact hinv

/-- Semantic Product View (ADR-009): composes two sound views over the SAME authoritative
    machine semantics `M`, ensuring both properties hold simultaneously on every concrete
    reachable machine state. -/
def View.product {P : Platform} {M : MachineSemantics P}
    (V₁ V₂ : View M) : View M where
  AbsState := V₁.AbsState × V₂.AbsState
  represents a s := V₁.represents a.1 s ∧ V₂.represents a.2 s
  transfer a l a' := V₁.transfer a.1 l a'.1 ∧ V₂.transfer a.2 l a'.2
  sim a s l s' hrep hstep := by
    rcases V₁.sim a.1 s l s' hrep.1 hstep with ⟨a₁', ht₁, hr₁⟩
    rcases V₂.sim a.2 s l s' hrep.2 hstep with ⟨a₂', ht₂, hr₂⟩
    exact ⟨(a₁', a₂'), ⟨ht₁, ht₂⟩, ⟨hr₁, hr₂⟩⟩

theorem View.product_sound {P : Platform} {M : MachineSemantics P}
    {V₁ V₂ : View M} {init : MachineState P}
    {a₁ : V₁.AbsState} {a₂ : V₂.AbsState}
    {Inv₁ : V₁.AbsState → Prop} {Inv₂ : V₂.AbsState → Prop}
    {Safe₁ Safe₂ : MachineState P → Prop}
    (hrep₁ : V₁.represents a₁ init) (hrep₂ : V₂.represents a₂ init)
    (hinv₁ : Inv₁ a₁) (hinv₂ : Inv₂ a₂)
    (hpres₁ : ∀ a l a', Inv₁ a → V₁.transfer a l a' → Inv₁ a')
    (hpres₂ : ∀ a l a', Inv₂ a → V₂.transfer a l a' → Inv₂ a')
    (hsafe₁ : ∀ a s, Inv₁ a → V₁.represents a s → Safe₁ s)
    (hsafe₂ : ∀ a s, Inv₂ a → V₂.represents a s → Safe₂ s) :
    ∀ s, Reachable M init s → Safe₁ s ∧ Safe₂ s := by
  let Vp := View.product V₁ V₂
  refine Vp.sound_reachable (a₀ := (a₁, a₂))
    (Inv := fun p => Inv₁ p.1 ∧ Inv₂ p.2)
    ⟨hrep₁, hrep₂⟩ ⟨hinv₁, hinv₂⟩ ?_ ?_
  · intro a l a' ⟨hi₁, hi₂⟩ ⟨ht₁, ht₂⟩
    exact ⟨hpres₁ a.1 l a'.1 hi₁ ht₁, hpres₂ a.2 l a'.2 hi₂ ht₂⟩
  · intro a s ⟨hi₁, hi₂⟩ ⟨hr₁, hr₂⟩
    exact ⟨hsafe₁ a.1 s hi₁ hr₁, hsafe₂ a.2 s hi₂ hr₂⟩

end Solver.Core
