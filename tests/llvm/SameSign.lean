import Solver.Llvm.Poison

open Klean.Llvm

private def state (x y : Nat) : Rt :=
  (({ mem := Mem.empty } : Rt).set "x" (.word x)).set "y" (.word y)

private def result (x y : Nat) (i : Instr) : Option Scalar :=
  (applyInstr (state x y) (some "c") i).bind fun r => evalScalar r 1 (.reg "c")

private def same (p : IcmpPred) : Instr := .icmpSameSign p 8 (.reg "x") (.reg "y")

-- Equal signs give the comparison bit, on either side of the sign boundary.
example : result 1 2 (same .slt) = some (.word 1) := by decide +kernel
example : result 200 130 (same .ult) = some (.word 0) := by decide +kernel
example : result 255 128 (same .sgt) = some (.word 1) := by decide +kernel

-- Differing signs give poison where the unflagged comparison gives a bit.
example : result 127 128 (same .ult) = some .poison := by decide +kernel
example : result 127 128 (.icmp .ult (.int 8) (.reg "x") (.reg "y")) =
    some (.word 1) := by decide +kernel

-- Only the low `w` bits decide the sign.
example : result 256 1 (same .eq) = some (.word 0) := by decide +kernel
