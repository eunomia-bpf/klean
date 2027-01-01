import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

private def count (b : Bound) : Value :=
  scalarTransfer [("x", b)] 8 (.count .population) [.reg "x"]

example : count (some ⟨64, 127⟩) = some (some ⟨1, 7⟩) := rfl
example : count (some ⟨255, 255⟩) = some (some ⟨8, 8⟩) := rfl
example : count none = some (some ⟨0, 8⟩) := rfl

-- Both endpoints have two ones. The interior value 11 has three.
example : count (some ⟨9, 12⟩) = some (some ⟨2, 3⟩) := rfl
example : (ScalarOp.count .population).eval 8 [.word 11] = some (.word 3) := rfl

-- Removing just one mask only tightens its own end of the interval.
example : count (some ⟨1, 255⟩) = some (some ⟨1, 8⟩) := rfl
example : count (some ⟨0, 254⟩) = some (some ⟨0, 7⟩) := rfl
example : count (some ⟨1, 254⟩) = some (some ⟨1, 7⟩) := rfl

-- The argument may carry high bits beyond the overload width.
example : count (some ⟨255, 256⟩) = some (some ⟨0, 8⟩) := rfl
example : (ScalarOp.count .population).eval 8 [.word 256] = some (.word 0) := rfl
example : scalarTransfer [] 1 (.count .population) [.int 1 (-1)] = some (some ⟨1, 1⟩) := rfl
example : scalarTransfer [] 8 (.count .population) [.poison] = none := rfl
example : scalarTransfer [] 8 (.count .population) [] = none := rfl
example : scalarTransfer [] 8 (.count .population) [.null, .null] = none := rfl
