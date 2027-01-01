import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

-- The largest positive i8 product still fits under the signed bound.
example : binary .mul { nsw := true } 8 ⟨127, 127⟩ ⟨1, 1⟩ = some (some ⟨127, 127⟩) := rfl

-- The sign-bit product is poison under nsw, but an unsigned-only product
-- at the same value is still defined.
example : binary .mul { nsw := true } 8 ⟨128, 128⟩ ⟨1, 1⟩ = none := rfl
example : binary .mul { nuw := true } 8 ⟨128, 128⟩ ⟨1, 1⟩ = some (some ⟨128, 128⟩) := rfl
example : binary .mul { nuw := true } 8 ⟨255, 255⟩ ⟨1, 1⟩ = some (some ⟨255, 255⟩) := rfl

-- A variable interval reaching the sign bit cannot be shown nsw-safe,
-- while the same interval stays within the unsigned bound.
example : binary .mul { nsw := true } 8 ⟨120, 135⟩ ⟨1, 1⟩ = none := rfl
example : binary .mul { nuw := true } 8 ⟨120, 135⟩ ⟨1, 1⟩ = some (some ⟨120, 135⟩) := rfl
example : binary .mul { nsw := true } 8 ⟨120, 127⟩ ⟨1, 1⟩ = some (some ⟨120, 127⟩) := rfl

-- The concrete replay agrees with the interval check at the boundary.
example : evalBinary .mul { nsw := true } 8 (.word 127) (.word 1) = some (.word 127) := by decide
example : evalBinary .mul { nsw := true } 8 (.word 64) (.word 2) = some .poison := by decide
example : evalBinary .mul { nuw := true } 8 (.word 64) (.word 2) = some (.word 128) := by decide
