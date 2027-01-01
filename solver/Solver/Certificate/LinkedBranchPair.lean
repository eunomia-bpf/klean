import Solver.Certificate.LinkedBranch
import Solver.Certificate.LinkedOperand

namespace Solver.Certificate.LinkedValue
open Klean.Llvm

def firstArg (f : Fn) (index : Nat) : Option Val := do
  let b ← callSite f index
  let st ← b.body.head?
  let .call c := st.body | none
  c.args.head?

/-- The linked first call and the first direct call in the entry block
agree on a literal first argument. A symbol inventory associates the
callee name with the destination. No execution of the callee is assumed. -/
def PairedCall (f : Fn) (symbol callee : String) (index addr bias : Nat)
    (xs : Chunks) (destination peak resume argument : Nat) : Prop :=
  f.name = symbol ∧
  LinkedBranch.Verified addr bias xs peak (.call (destination + bias) resume argument) ∧
  (∃ operand, firstArg f index = some operand ∧ ∀ rt, evalVal rt 64 operand = some argument) ∧
  ∃ b, callSite f index = some b ∧ ∀ rt resolve, ∃ reply,
    Effect.next resolve ⟨f, b, rt⟩ = .vis (.call callee) reply

theorem pairedCall {f : Fn} {symbol callee : String} {index addr bias destination peak resume argument : Nat}
    {xs : Chunks}
    (ok : f.name = symbol ∧ calls f index callee = true ∧
      firstArg f index = some (.int 64 argument) ∧ argument < 2^64 ∧
      LinkedBranch.check peak (BitVec.ofNat 64 (addr + bias)) 0 none xs =
        some (.call (destination + bias) resume argument)) :
    PairedCall f symbol callee index addr bias xs destination peak resume argument := by
  obtain ⟨name, call, given, fits, code⟩ := ok
  refine ⟨name, LinkedBranch.verified code, ⟨_, given, ?_⟩, ?_⟩
  · intro rt
    have lt : (argument : Int) < 2^64 := by exact_mod_cast fits
    change some (mask 64 (argument : Int)) = some argument
    unfold mask
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) lt, Int.toNat_natCast]
  unfold calls at call
  split at call <;> try contradiction
  next label st c rest term eq =>
    split at call <;> try contradiction
    next n target =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at call
      obtain ⟨rfl, ext⟩ := call
      refine ⟨_, eq, fun rt resolve => ?_⟩
      simp [Effect.next, Effect.internal, ext, target]

end Solver.Certificate.LinkedValue
