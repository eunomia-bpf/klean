import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

private def sat (minus : Bool) (x y : Bound) : Value :=
  scalarTransfer [("x", x), ("y", y)] 8 (.saturate false minus) [.reg "x", .reg "y"]

example : sat false (some ⟨248, 254⟩) (some ⟨2, 6⟩) = some (some ⟨250, 255⟩) := rfl
example : sat true (some ⟨2, 6⟩) (some ⟨3, 4⟩) = some (some ⟨0, 3⟩) := rfl

-- Both endpoints can saturate. Subtraction reverses the second interval.
example : sat false (some ⟨253, 255⟩) (some ⟨2, 7⟩) = exactWord 255 := rfl
example : sat true (some ⟨2, 7⟩) (some ⟨7, 9⟩) = exactWord 0 := rfl
example : sat true (some ⟨10, 12⟩) (some ⟨5, 9⟩) = some (some ⟨1, 7⟩) := rfl

-- Clip raw register words before arithmetic. 256 becomes zero at i8.
example : sat false (some ⟨255, 256⟩) (some ⟨1, 1⟩) = some (some ⟨1, 255⟩) := rfl
example : sat true (some ⟨7, 7⟩) (some ⟨255, 256⟩) = some (some ⟨0, 7⟩) := rfl
example : sat false none (some ⟨255, 255⟩) = exactWord 255 := rfl
example : scalarTransfer [] 1 (.saturate false false) [.int 1 1, .int 1 1] = exactWord 1 := rfl

-- Poison still propagates even if all defined operands give the same result.
example : scalarTransfer [] 8 (.saturate false false) [.poison, .int 8 255] = none := rfl
example : scalarTransfer [] 8 (.saturate false true) [.null, .poison] = none := rfl
example : scalarTransfer [] 8 (.saturate false true) [.null] = none := rfl
example : scalarTransfer [] 8 (.saturate false false) [.null, .null, .null] = none := rfl
