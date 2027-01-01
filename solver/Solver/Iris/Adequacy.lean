import Solver.Resource.Shared

/-! Interpret the authoritative counter directly from a machine observation.
The part outside the current invocation is retained across ownership updates. -/

namespace Solver.Resource.Shared
open Solver.Core _root_.Iris _root_.Iris.ORA _root_.CommMonoidLike

variable {P : Platform}

/-- The authority is read from the machine. The fragment describes the
invocation's share and can be separated from other owners. -/
def StateInterp (read : MachineState P → Nat) (s : MachineState P) (held : Nat) :
    UPred (Auth Nat) := UPred.ownM (view (read s) held)

theorem stateInterp_update {read : MachineState P → Nat} {s t : MachineState P}
    {held held' frame : Nat} (before : read s = frame + held)
    (after : read t = frame + held') (R : UPred (Auth Nat)) :
    StateInterp read s held ∗ R ⊢ |==> (StateInterp read t held' ∗ R) :=
  view_update (by omega) R

/-- A fragment fits the observed word exactly when it is a possible share.
In particular the ownership update cannot be justified by an invalid input. -/
theorem view_valid_iff {count held : Nat} : (✓ view count held) ↔ held ≤ count := by
  rw [view, Auth.auth_both_valid]
  constructor
  · rintro ⟨h, _⟩
    obtain ⟨k, eq⟩ := h 0
    change count = held + k at eq
    omega
  · intro le
    exact ⟨fun n => incN_of_inc n (included_iff.mpr ⟨count - held, by omega⟩), trivial⟩

/-- At each reachable state the machine backs a valid fragment. The invocation
may consume and acquire units, but the rest of the authority stays framed.
Only zero-delta summaries give equality on return. -/
structure Adequate (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → World) (frame : Nat) (th : Thread) : Prop where
  safe : ContractSatisfied M init (contract read frame [th])
  initial : ✓ view (read init).count th.held
  owned : ∀ s, Reachable M init s →
    ∃ h, (read s).count = frame + h ∧ (✓ view (read s).count h) ∧
      (∀ R : UPred (Auth Nat),
        StateInterp (fun x => (read x).count) init th.held ∗ R ⊢
          |==> (StateInterp (fun x => (read x).count) s h ∗ R)) ∧
      ((read s).stacks = [[]] → h = th.held ∧ (read s).count = (read init).count)

theorem adequate {t : Tree} {M : MachineSemantics P} {init : MachineState P}
    {read : MachineState P → World} {frame : Nat} {th : Thread}
    (ok : check t = true) (valid : th.Checked t) (net : th.fn.sum.deltas = [0])
    (ledger : AllAssumptionsHold (residual t M init read frame [th])) :
    Adequate M init read frame th := by
  have cert := verified ok (fun x mem => (List.mem_singleton.mp mem).symm ▸ valid)
    M init read ledger
  have before : (read init).count = frame + th.held := by
    rw [ledger.1]
    simp [start]
  refine ⟨cert, view_valid_iff.mpr (by omega), fun s reach => ?_⟩
  have safe : Safe frame [th] (read s) := cert.reachPost s reach
  have kept := safe.kept
  have after : (read s).count = frame + ((read s).count - frame) := by omega
  refine ⟨_, after, view_valid_iff.mpr (by omega), stateInterp_update before after, ?_⟩
  intro done
  obtain ⟨final, who, count, delta⟩ := safe.returned (by simp [done])
  obtain ⟨⟨x, h⟩, rest, rfl, rfl, tail⟩ := List.map_eq_cons_iff.mp who
  have empty : rest = [] := List.map_eq_nil_iff.mp tail
  subst rest
  have change := delta (x, h) (by simp)
  simp only at net before
  simp [net] at change
  simp at count
  simp only
  omega

end Solver.Resource.Shared
