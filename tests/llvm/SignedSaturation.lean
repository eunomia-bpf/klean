import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

private def sat (minus : Bool) (x y : Bound) : Value :=
  scalarTransfer [("x", x), ("y", y)] 8 (.saturate true minus) [.reg "x", .reg "y"]

-- Saturate either endpoint, including when the whole interval overflows.
example : sat false (some ⟨118, 125⟩) (some ⟨3, 7⟩) = some (some ⟨121, 127⟩) := rfl
example : sat false (some ⟨128, 130⟩) (some ⟨240, 250⟩) = exactWord 128 := rfl
example : sat true (some ⟨120, 126⟩) (some ⟨240, 249⟩) = exactWord 127 := rfl
example : sat true (some ⟨134, 134⟩) (some ⟨0, 127⟩) = some (some ⟨128, 134⟩) := rfl

-- A sign-crossing input can have a one-sided result. An output spanning
-- negative values and zero needs both 255 and 0 in word order.
example : sat false none (some ⟨128, 128⟩) = some (some ⟨128, 255⟩) := rfl
example : sat true (some ⟨127, 127⟩) (some ⟨255, 256⟩) = some (some ⟨0, 127⟩) := rfl
example : sat true (some ⟨4, 5⟩) (some ⟨5, 6⟩) = some (some ⟨0, 255⟩) := rfl
example : scalarTransfer [] 1 (.saturate true false) [.int 1 1, .int 1 1] = exactWord 1 := rfl
example : scalarTransfer [] 1 (.saturate true true) [.null, .int 1 1] = exactWord 0 := rfl

example : scalarTransfer [] 8 (.saturate true true) [.poison, .null] = none := rfl
example : scalarTransfer [] 8 (.saturate true false) [.null, .poison] = none := rfl
example : scalarTransfer [] 8 (.saturate true true) [.null] = none := rfl
example : scalarTransfer [] 8 (.saturate true false) [.null, .null, .null] = none := rfl
