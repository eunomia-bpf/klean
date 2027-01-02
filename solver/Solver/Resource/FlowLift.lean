import Solver.Core.Contract
import Solver.Resource.Net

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

/-- The same observation ledger suffices with or without a peak bound. -/
theorem observed_steps {t : Tree} {M : MachineSemantics P} {init m : MachineState P}
    {read : MachineState P → State} {f c₀ : Nat} {B : Block}
    (ledger : AllAssumptionsHold (residual t M init read f B c₀)) (reach : Reachable M init m) :
    Steps t (initial f B c₀) (read m) := by
  have both : Reachable M init m ∧ Steps t (initial f B c₀) (read m) := by
    refine Reachable.invariant_induction (M := M) (init := init)
      (Inv := fun m => Reachable M init m ∧ Steps t (initial f B c₀) (read m))
      ⟨.refl _, by rw [ledger.1]; exact .refl _⟩ ?_ m reach
    intro a l b h step
    exact ⟨h.1.step step, h.2.trans (ledger.2.1 a l b h.1 step)⟩
  exact both.2

theorem verified {t : Tree} (ok : check t = true) (f : Nat) : Verified t f := by
  intro F B hf hb c₀ req P M init read ledger
  exact ⟨ledger.1, fun _ _ _ _ _ => trivial,
    fun _ reach => sound ok hf hb req (observed_steps ledger reach), fun _ _ _ => trivial⟩

/-- Net-only replay establishes underflow freedom and return deltas. -/
theorem verifiedNet {t : Tree} (ok : checkNet t = true) {f : Nat} {F : Fn} {B : Block}
    (hf : t.lookup f = some F) (hb : F.blocks[0]? = some B) {c₀ : Nat} (req : F.sum.req ≤ c₀)
    (M : MachineSemantics P) (init : MachineState P) (read : MachineState P → State)
    (ledger : AllAssumptionsHold (residual t M init read f B c₀)) :
    ContractSatisfied M init
      { contract read F.sum f B c₀ with post := fun m => NetSafe F.sum c₀ (read m) } :=
  ⟨ledger.1, fun _ _ _ _ _ => trivial,
    fun _ reach => soundNet ok hf hb req (observed_steps ledger reach), fun _ _ _ => trivial⟩

end Solver.Resource
