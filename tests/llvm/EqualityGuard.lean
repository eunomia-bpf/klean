import Solver.Llvm.ReducedProduct

open Klean.Llvm Reduced

-- A single span cannot express a hole. An impossible branch must not
-- manufacture a new value outside its incoming range either.
example : (Span.mk 3 7).equalGuard 5 false = ⟨3, 7⟩ := by decide +kernel
example : (Span.mk 3 7).equalGuard 8 true = ⟨3, 7⟩ := by decide +kernel
example : (Span.mk 0 0).equalGuard 0 false = ⟨0, 0⟩ := by decide +kernel

private def branch (s : Span) (pred : IcmpPred) (literal : Int) (taken : Bool) : Value :=
  let regs : Env := [("x", some s)]
  let test := testOf ⟨regs, none⟩
    ⟨some "flag", .icmp pred (.int 8) (.int 8 literal) (.reg "x")⟩
  lookup (refineBranch regs test (.reg "flag") taken) "x"

example : branch ⟨3, 7⟩ .eq 5 true = some (some ⟨5, 5⟩) := by decide +kernel
example : branch ⟨3, 7⟩ .ne 3 true = some (some ⟨4, 7⟩) := by decide +kernel
example : branch ⟨0, 255⟩ .ne (-1) true = some (some ⟨0, 254⟩) := by decide +kernel
example : branch ⟨0, 255⟩ .ne (-1) false = some (some ⟨255, 255⟩) := by decide +kernel

-- Zero and 256 both compare equal to zero at i8.
example : branch ⟨0, 256⟩ .eq 0 true = some (some ⟨0, 256⟩) := by decide +kernel
example (a : State) : testOf a ⟨some "flag", .icmp .eq .ptr (.reg "x") .null⟩ = none := rfl
