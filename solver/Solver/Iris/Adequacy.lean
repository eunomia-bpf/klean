import Solver.Core.Contract
import Solver.ThirdParty.Iris
import Iris.Algebra.Lib.ExclAuth

/-! The authority observes physical memory. A separate fragment records
the caller's count. Updating only the authority must respect that fragment. -/
namespace Solver.Iris
open Solver.Core _root_.Iris _root_.Iris.ORA _root_.Iris.ExclAuth

abbrev Counter := ExclAuthR (A := DiscreteO Nat)

variable {P : Platform} (read : PhysicalMemory → Nat)

def StateInterp (s : MachineState P) : Counter := ●E (DiscreteO.mk (read s.memory))

/-- Frame-preserving updates of the authority alone cannot change the count.
Updating both halves together would not justify this conclusion. -/
theorem agreement {s t : MachineState P} (upd : StateInterp read s ~~> StateInterp read t) :
    read t.memory = read s.memory := by
  let old := DiscreteO.mk (read s.memory)
  have valid : ✓ (StateInterp read t • ◯E old) :=
    valid_iff_validN.mpr fun n => upd n (some (◯E old)) ExclAuth.validN
  exact congrArg DiscreteO.car (ExclAuth.agree valid)

def Stable (s t : MachineState P) : Prop :=
  read t.memory = read s.memory ∧ ∀ frame : UPred Counter,
    (UPred.ownM (StateInterp read s) ∗ frame ⊢ |==> (UPred.ownM (StateInterp read t) ∗ frame))

theorem adequate {s t : MachineState P} (upd : StateInterp read s ~~> StateInterp read t) :
    Stable read s t :=
  ⟨agreement read upd, UPred.ownM_update_frame upd⟩

theorem preserve {s t : MachineState P} (eq : t.memory = s.memory) : Stable read s t := by
  apply adequate
  unfold StateInterp
  rw [eq]

end Solver.Iris
