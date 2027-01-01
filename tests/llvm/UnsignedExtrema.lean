import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

-- The order of the words is reversed at the declared width.
example : (ScalarOp.limit false false).eval 8 [.word 511, .word 512] = some (.word 0) := rfl
example : (ScalarOp.limit false true).eval 8 [.word 511, .word 512] = some (.word 255) := rfl

private def wide : Env := [("x", some ⟨510, 511⟩), ("y", some ⟨512, 513⟩)]

example : scalarTransfer wide 8 (.limit false false) [.reg "x", .reg "y"] =
    some (some ⟨0, 255⟩) := rfl
example : scalarTransfer wide 8 (.limit false true) [.reg "x", .reg "y"] =
    some (some ⟨0, 255⟩) := rfl

example : scalarTransfer wide 8 (.limit false false) [.reg "x"] = none := rfl
example : scalarTransfer wide 8 (.limit false true) [.reg "x", .reg "y", .reg "x"] = none := rfl
