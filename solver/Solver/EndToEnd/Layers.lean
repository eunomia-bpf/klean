import Solver.EndToEnd.RelyGuarantee

/-! Move a component proof down one layer. A component proved on an abstract
machine becomes a component of a concrete machine, where it composes with
components proved on other machines or directly on the concrete one.

Only the steps the component owns are simulated. Other steps need only respect
its concrete rely relation, so no simulation of the whole concrete machine is
required. The abstract machine may have a different platform. The result is
again a component, so the construction repeats for each further layer. -/
namespace Solver.EndToEnd.RelyGuarantee
open Solver.Core

/-- Finite reflexive-transitive closure of a state relation. -/
inductive Star {α : Type} (r : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Star r a a
  | head {a b c : α} : r a b → Star r b c → Star r a c

variable {Q : Platform} {N : MachineSemantics Q} {abstractInit : MachineState Q}

/-- A finite abstract execution in which every step belongs to `C`. It may be
empty, which is how a hidden concrete instruction is matched. -/
inductive Run (C : Component N abstractInit) : MachineState Q → MachineState Q → Prop where
  | refl (u : MachineState Q) : Run C u u
  | head {u v w : MachineState Q} {l : Label} :
      N.step u l v → C.owns u l v → Run C v w → Run C u w

theorem Run.single {C : Component N abstractInit} {u v : MachineState Q} {l : Label}
    (step : N.step u l v) (own : C.owns u l v) : Run C u v :=
  .head step own (.refl v)

/-- The abstract obligations hold along an owned run. -/
theorem Run.sound {C : Component N abstractInit} {u v : MachineState Q}
    (run : Run C u v) (held : C.inv u) : C.inv v ∧ Star C.guarantee u v := by
  induction run with
  | refl u => exact ⟨held, .refl u⟩
  | head step own _ ih =>
    have done := C.local_step _ _ _ held step own
    have rest := ih done.2
    exact ⟨rest.1, .head done.1 rest.2⟩

theorem Component.stable_star (C : Component N abstractInit) {u v : MachineState Q}
    (moves : Star C.rely u v) (held : C.inv u) : C.inv v := by
  induction moves with
  | refl => exact held
  | head move _ ih => exact ih (C.stable _ _ held move)

variable {P : Platform}

/-- What relates a concrete implementation to the abstract component `C`. -/
structure Refines (M : MachineSemantics P) (init : MachineState P)
    (C : Component N abstractInit) where
  rel : MachineState P → MachineState Q → Prop
  owns : MachineState P → Label → MachineState P → Prop
  rely : MachineState P → MachineState P → Prop
  guarantee : MachineState P → MachineState P → Prop
  start : rel init abstractInit
  /-- Each owned concrete step is matched by owned abstract steps. The concrete
  guarantee is established here, where both ends of the match are known. -/
  sim : ∀ s l t u, rel s u → C.inv u → M.step s l t → owns s l t →
    guarantee s t ∧ ∃ v, Run C u v ∧ rel t v
  /-- Interference tolerated concretely looks like tolerated abstract interference. -/
  env : ∀ s t u, rel s u → C.inv u → rely s t → ∃ v, Star C.rely u v ∧ rel t v

namespace Refines
variable {M : MachineSemantics P} {init : MachineState P} {C : Component N abstractInit}

/-- The concrete component. Its invariant states that some abstract state
satisfying the abstract invariant is represented. -/
def component (R : Refines M init C) : Component M init where
  inv s := ∃ u, R.rel s u ∧ C.inv u
  owns := R.owns
  rely := R.rely
  guarantee := R.guarantee
  start := ⟨abstractInit, R.start, C.start⟩
  local_step s l t held step own := by
    obtain ⟨u, related, inv⟩ := held
    obtain ⟨guar, v, run, after⟩ := R.sim s l t u related inv step own
    exact ⟨guar, v, after, (run.sound inv).1⟩
  stable s t held rely := by
    obtain ⟨u, related, inv⟩ := held
    obtain ⟨v, moves, after⟩ := R.env s t u related inv rely
    exact ⟨v, after, C.stable_star moves inv⟩

/-- Read an abstract invariant consequence on the concrete machine. -/
theorem project (R : Refines M init C) {s : MachineState P} {Safe : MachineState P → Prop}
    (reflect : ∀ u, R.rel s u → C.inv u → Safe s) (held : R.component.inv s) : Safe s := by
  obtain ⟨u, related, inv⟩ := held
  exact reflect u related inv

end Refines
end Solver.EndToEnd.RelyGuarantee
