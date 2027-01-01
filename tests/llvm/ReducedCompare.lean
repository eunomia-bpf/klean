import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

-- An unknown operand can still carry poison.
example : inferValue ⟨[], none⟩ (.icmp .ult (.int 8) (.reg "x") (.int 8 1)) = none := by
  decide +kernel

private def compare8 (p : IcmpPred) (a b : Span) : Value :=
  inferValue ⟨[("x", some a), ("y", some b)], none⟩
    (.icmp p (.int 8) (.reg "x") (.reg "y"))

-- A shared endpoint distinguishes strict from non-strict comparisons.
example : compare8 .ult ⟨1, 4⟩ ⟨4, 9⟩ = some (some ⟨0, 1⟩) := by decide +kernel
example : compare8 .ule ⟨1, 4⟩ ⟨4, 9⟩ = exactWord 1 := by decide +kernel
example : compare8 .ugt ⟨1, 4⟩ ⟨4, 9⟩ = exactWord 0 := by decide +kernel
example : compare8 .uge ⟨1, 3⟩ ⟨4, 9⟩ = exactWord 0 := by decide +kernel

-- Equal ranges do not establish equality unless both are singletons.
example : compare8 .eq ⟨4, 4⟩ ⟨4, 4⟩ = exactWord 1 := by decide +kernel
example : compare8 .ne ⟨4, 4⟩ ⟨4, 4⟩ = exactWord 0 := by decide +kernel
example : compare8 .eq ⟨1, 4⟩ ⟨1, 4⟩ = some (some ⟨0, 1⟩) := by decide +kernel
example : compare8 .ne ⟨4, 8⟩ ⟨0, 3⟩ = exactWord 1 := by decide +kernel

-- Signed and unsigned orders differ. Straddling the sign bit loses order.
example : compare8 .slt ⟨128, 255⟩ ⟨0, 7⟩ = exactWord 1 := by decide +kernel
example : compare8 .sle ⟨0, 7⟩ ⟨128, 255⟩ = exactWord 0 := by decide +kernel
example : compare8 .sgt ⟨1, 2⟩ ⟨128, 255⟩ = exactWord 1 := by decide +kernel
example : compare8 .sge ⟨127, 128⟩ ⟨0, 0⟩ = some (some ⟨0, 1⟩) := by decide +kernel

-- Full register words can wrap at the comparison width. Pointer order is
-- supplied by the runtime, so integer endpoint comparisons do not apply.
example : compare8 .ult ⟨0, 0⟩ ⟨255, 256⟩ = some (some ⟨0, 1⟩) := by decide +kernel
example : inferValue ⟨[("p", some ⟨2^64, 2^64⟩)], none⟩
    (.icmp .ugt .ptr (.reg "p") .null) = some (some ⟨0, 1⟩) := by decide +kernel
example : inferValue ⟨[], none⟩
    (.icmp .eq (.int 0) (.int 32 4294967296) (.int 32 0)) = exactWord 1 := by decide +kernel
