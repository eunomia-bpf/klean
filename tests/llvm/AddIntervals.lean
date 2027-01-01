import Solver.Llvm.ReducedProduct

open Klean.Llvm.Reduced

-- The first carry may land exactly at zero. Two maximum operands carry only once.
example : binary .add { nsw := true } 8 ⟨252, 255⟩ ⟨4, 8⟩ = some (some ⟨0, 7⟩) := rfl
example : binary .add {} 8 ⟨255, 255⟩ ⟨255, 255⟩ = some (some ⟨254, 254⟩) := rfl
example : binary .add {} 1 ⟨1, 1⟩ ⟨1, 1⟩ = some (some ⟨0, 0⟩) := rfl

-- Across the carry boundary both 255 and 0 occur. Only definedness survives.
example : binary .add { nsw := true } 8 ⟨252, 255⟩ ⟨3, 4⟩ = some none := rfl
example : binary .add { nuw := true } 8 ⟨252, 255⟩ ⟨3, 4⟩ = none := rfl

-- Check both flags independently, including overflow at just one endpoint.
example : binary .add { nuw := true } 8 ⟨5, 8⟩ ⟨252, 255⟩ = none := rfl
example : binary .add { nsw := true } 8 ⟨128, 129⟩ ⟨255, 255⟩ = none := rfl
example : binary .add { nsw := true } 8 ⟨126, 127⟩ ⟨1, 1⟩ = none := rfl
example : binary .add { nuw := true } 8 ⟨126, 127⟩ ⟨1, 1⟩ = some (some ⟨127, 128⟩) := rfl
example : binary .add { nuw := true, nsw := true } 8 ⟨249, 250⟩ ⟨4, 5⟩ =
    some (some ⟨253, 255⟩) := rfl
