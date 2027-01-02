import Solver.Core.MustReach

/-! Frame preservation, boundary composition, and first-order dispatch of
checked block rules. All segments use the same underlying relation. -/
namespace Solver.Certificate
open Solver.Core

variable {P : Platform} {M : MachineSemantics P} {A : Type}

/-- The caller chooses any predicate on the projected state. The contract
allows stuttering, but cannot supply progress on behalf of the callee. -/
structure FrameContract (M : MachineSemantics P) (proj : MachineState P → A)
    (F : A → Prop) where
  localStep : A → Label → A → Prop
  frame : ∀ s l t, M.step s l t → proj t = proj s ∨ localStep (proj s) l (proj t)
  stable : ∀ a l b, F a → localStep a l b → F b

theorem FrameContract.preserve {proj : MachineState P → A} {F : A → Prop}
    (c : FrameContract M proj F) {Q : MachineState P → Prop} {s : MachineState P}
    (h : MustReach M.edge Q s) (init : F (proj s)) :
    MustReach M.edge (fun t => Q t ∧ F (proj t)) s := by
  have safe := View.frameLift_sound (M := M) proj c.localStep c.frame init c.stable
  suffices lift : ∀ t, MustReach M.edge Q t → Reachable M s t →
      MustReach M.edge (fun u => Q u ∧ F (proj u)) t from lift s h (.refl s)
  intro t path start
  induction path with
  | done post => exact .done ⟨post, safe _ start⟩
  | next progress _ ih =>
    refine .next progress fun u e => ih u e ?_
    obtain ⟨_, he⟩ := e
    exact start.step he

variable {S : Type} {step : S → S → Prop} {pre enter resume post : S → Prop}

/-- The boundary segment runs from the entry predicate to the return predicate. -/
structure SyscallSpec (step : S → S → Prop) (enter resume : S → Prop) : Prop where
  boundary : BlockSpec step enter resume

theorem syscall_compose (user : BlockSpec step pre enter)
    (os : SyscallSpec step enter resume) (cont : BlockSpec step resume post)
    {s : S} (start : pre s) : MustReach step post s :=
  (MustReach.of_step (user.run s start)).bind fun t ht =>
    (MustReach.of_step (os.boundary.run t ht)).bind fun u hu =>
      MustReach.of_step (cont.run u hu)

/-- One rule index per static cutpoint. No dynamic states or proofs on the wire. -/
structure CutpointCert where
  rules : Array Nat

namespace CutpointCert
variable {I R : Type} {n : Nat} {site : I → Fin n} {inv : I → S → Prop}
  {rank : I → R} {lt : R → R → Prop}

/-- Each library entry proves a local obligation at its own site for *all*
logical indices there. Several implementations may cover the same site. -/
structure Rule (site : I → Fin n) (step : S → S → Prop) (inv : I → S → Prop)
    (post : S → Prop) (rank : I → R) (lt : R → R → Prop) where
  atSite : Fin n
  run : ∀ i, site i = atSite → BlockSpec step (inv i)
    (fun t => post t ∨ ∃ j, inv j t ∧ lt (rank j) (rank i))

abbrev Library (site : I → Fin n) (step : S → S → Prop) (inv : I → S → Prop)
    (post : S → Prop) (rank : I → R) (lt : R → R → Prop) :=
  Array (Rule site step inv post rank lt)

/-- Check coverage in one pass with two array lookups per site. A missing
or out-of-range reference and a proof for the wrong site all fail closed. -/
def check (lib : Library site step inv post rank lt) (cert : CutpointCert) : Bool :=
  cert.rules.size == n && (List.finRange n).all fun k =>
    (((cert.rules[k.val]?).bind fun j => lib[j]?).map Rule.atSite) == some k

theorem check_sound (lib : Library site step inv post rank lt) (wf : WellFounded lt)
    {cert : CutpointCert} {i : I} {s : S} (start : inv i s)
    (accepted : check lib cert = true) : MustReach step post s := by
  suffices sim : CutpointSim step inv post rank lt from sim.total start
  refine ⟨wf, fun j => ?_⟩
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp accepted).2
    (site j) (List.mem_finRange _)
  have eq := eq_of_beq hit
  cases h : (cert.rules[(site j).val]?).bind (fun k => lib[k]?) with
  | none => simp [h] at eq
  | some rule =>
    simp [h] at eq
    exact rule.run j eq.symm

end CutpointCert
end Solver.Certificate
