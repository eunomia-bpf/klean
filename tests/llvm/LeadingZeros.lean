import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

private def leading (b : Bound) (flag : Val) : Value :=
  scalarTransfer [("x", b)] 8 (.count .leading) [.reg "x", flag]

-- Endpoint order reverses, including across a power of two.
example : leading (some ⟨7, 8⟩) (.int 1 1) = some (some ⟨4, 5⟩) := rfl
example : leading (some ⟨128, 255⟩) (.int 1 0) = exactWord 0 := rfl
example : leading (some ⟨0, 0⟩) (.int 1 0) = exactWord 8 := rfl
example : leading (some ⟨0, 1⟩) (.int 1 1) = none := rfl
example : leading none (.int 1 0) = some (some ⟨0, 8⟩) := rfl

-- A positive raw word can become zero after truncation.
example : BitCount.leading.eval 8 [.word 256, .word 1] = some .poison := rfl
example : leading (some ⟨255, 256⟩) (.int 1 1) = none := rfl
example : leading (some ⟨255, 256⟩) (.int 1 0) = some (some ⟨0, 8⟩) := rfl

example : leading (some ⟨1, 1⟩) (.reg "x") = none := rfl
example : leading (some ⟨1, 1⟩) (.int 1 2) = none := rfl
example : scalarTransfer [] 8 (.count .leading) [.poison, .int 1 0] = none := rfl
example : scalarTransfer [] 8 (.count .leading) [.null] = none := rfl
example : scalarTransfer [] 1 (.count .leading) [.int 1 1, .int 1 1] = exactWord 0 := rfl
