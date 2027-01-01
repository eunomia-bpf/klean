import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

private def trailing (b : Bound) (flag : Int) : Value :=
  scalarTransfer [("x", b)] 8 (.count .trailing) [.reg "x", .int 1 flag]

-- Both endpoints are odd. The largest count occurs at 16.
example : trailing (some ⟨13, 19⟩) 1 = some (some ⟨0, 4⟩) := rfl
example : (ScalarOp.count .trailing).eval 8 [.word 16, .word 1] = some (.word 4) := rfl
example : trailing (some ⟨17, 19⟩) 0 = some (some ⟨0, 1⟩) := rfl
example : trailing (some ⟨16, 19⟩) 0 = some (some ⟨0, 4⟩) := rfl
example : trailing (some ⟨24, 24⟩) 1 = some (some ⟨3, 3⟩) := rfl
example : trailing (some ⟨0, 0⟩) 0 = some (some ⟨8, 8⟩) := rfl
example : trailing none 0 = some (some ⟨0, 8⟩) := rfl
example : trailing none 1 = none := rfl

-- Check the zero flag after clipping to the overloaded width.
example : trailing (some ⟨255, 256⟩) 1 = none := rfl
example : (ScalarOp.count .trailing).eval 8 [.word 256, .word 1] = some .poison := rfl
example : trailing (some ⟨1, 255⟩) 2 = none := rfl
example : scalarTransfer [] 8 (.count .trailing) [.poison, .int 1 0] = none := rfl
example : scalarTransfer [] 8 (.count .trailing) [.null] = none := rfl
example : scalarTransfer [("f", some ⟨0, 0⟩)] 8 (.count .trailing) [.null, .reg "f"] = none := rfl
example : scalarTransfer [] 1 (.count .trailing) [.int 1 1, .int 1 1] = exactWord 0 := rfl
