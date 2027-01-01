import Solver.Core.Contract
import Solver.Resource.Compose

/-! Lift checked counter summaries to any machine with a call-stack observation.
The observation is a premise. It is not derived from compiled code here.
One machine step may correspond to no summary step or to several. -/

namespace Solver.Resource
open Solver.Core

variable {P : Platform}

def contract (read : MachineState P → State) (s : Summary) (f : Nat) (B : Block) (c₀ : Nat) :
    Contract P where
  pre m := read m = initial f B c₀
  post m := Safe s c₀ (read m)
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

def residual (t : Tree) (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → State) (f : Nat) (B : Block) (c₀ : Nat) : List Assumption :=
  [⟨"entry, call stack and counter binding", .binaryBinding, read init = initial f B c₀⟩,
   ⟨"control flow, callee identity and excluded effects", .binaryBinding,
    ∀ m l m', Reachable M init m → M.step m l m' → Steps t (read m) (read m')⟩]

def Verified (t : Tree) (f : Nat) : Prop :=
  ∀ F B, t.lookup f = some F → F.blocks[0]? = some B → ∀ c₀, F.sum.req ≤ c₀ →
    ∀ {P : Platform} (M : MachineSemantics P) (init : MachineState P)
      (read : MachineState P → State),
      AllAssumptionsHold (residual t M init read f B c₀) →
        ContractSatisfied M init (contract read F.sum f B c₀)

theorem verified {t : Tree} (ok : check t = true) (f : Nat) : Verified t f := by
  intro F B hf hb c₀ req P M init read ledger
  have start := ledger.1
  refine ⟨start, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  intro m reach
  have run : Steps t (initial f B c₀) (read m) := by
    have both : Reachable M init m ∧ Steps t (initial f B c₀) (read m) := by
      refine Reachable.invariant_induction (M := M) (init := init)
        (Inv := fun m => Reachable M init m ∧ Steps t (initial f B c₀) (read m))
        ⟨.refl _, by rw [start]; exact .refl _⟩ ?_ m reach
      intro a l b h step
      refine ⟨h.1.step step, ?_⟩
      exact h.2.trans (ledger.2.1 a l b h.1 step)
    exact both.2
  exact sound ok hf hb req run

end Solver.Resource
