import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

private def transfer (high : Bool) (x y : Span) : Value :=
  scalarTransfer [("x", some x), ("y", some y)] 8 (.limit true high) [.reg "x", .reg "y"]

-- A signed clamp can recover a single sign half from a full byte.
example : transfer true ⟨0, 255⟩ ⟨1, 1⟩ = some (some ⟨1, 127⟩) := by decide +kernel
example : transfer false ⟨0, 255⟩ ⟨252, 252⟩ = some (some ⟨128, 252⟩) := by decide +kernel

-- The signed order reverses the order of the two halves.
example : transfer true ⟨128, 255⟩ ⟨4, 9⟩ = some (some ⟨4, 9⟩) := by decide +kernel
example : transfer false ⟨4, 9⟩ ⟨128, 255⟩ = some (some ⟨128, 255⟩) := by decide +kernel
example : transfer true ⟨128, 249⟩ ⟨240, 252⟩ = some (some ⟨240, 252⟩) := by decide +kernel

-- A signed result spanning zero includes both unsigned endpoints.
example : transfer false ⟨127, 128⟩ ⟨2, 2⟩ = some (some ⟨0, 255⟩) := by decide +kernel
example : transfer true ⟨510, 511⟩ ⟨512, 513⟩ = some (some ⟨0, 255⟩) := by decide +kernel
example : scalarTransfer [] 1 (.limit true true) [.int 1 1, .int 1 0] = exactWord 0 := by
  decide +kernel

example : scalarTransfer [] 8 (.limit true false) [.int 8 1] = none := rfl
example : scalarTransfer [] 8 (.limit true true) [.int 8 1, .int 8 2, .int 8 3] = none := rfl
example : scalarTransfer [] 8 (.limit true false) [.int 8 128, .poison] = none := rfl
