import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

-- All four sign combinations, including nonintegral quotients.
example : binary .sdiv {} 8 ⟨12, 15⟩ ⟨2, 3⟩ = some (some ⟨4, 7⟩) := rfl
example : binary .sdiv {} 8 ⟨12, 15⟩ ⟨253, 254⟩ = some (some ⟨249, 252⟩) := rfl
example : binary .sdiv {} 8 ⟨241, 244⟩ ⟨2, 3⟩ = some (some ⟨249, 252⟩) := rfl
example : binary .sdiv {} 8 ⟨241, 244⟩ ⟨253, 254⟩ = some (some ⟨4, 7⟩) := rfl

-- A strictly negative dividend can still give zero. A span including
-- both -1 and zero occupies both ends of the unsigned word.
example : binary .sdiv {} 8 ⟨254, 255⟩ ⟨3, 4⟩ = exactWord 0 := rfl
example : binary .sdiv {} 8 ⟨254, 255⟩ ⟨2, 4⟩ = some none := rfl
example : binary .sdiv {} 8 ⟨127, 128⟩ ⟨2, 3⟩ = some none := rfl

-- Keep signed minimum at its original width and exclude immediate faults.
example : binary .sdiv {} 8 ⟨128, 128⟩ ⟨1, 1⟩ = exactWord 128 := rfl
example : binary .sdiv {} 8 ⟨128, 128⟩ ⟨254, 254⟩ = exactWord 64 := rfl
example : binary .sdiv {} 8 ⟨128, 128⟩ ⟨254, 255⟩ = none := rfl
example : binary .sdiv {} 8 ⟨12, 15⟩ ⟨0, 3⟩ = none := rfl
example : binary .sdiv { exact := true } 8 ⟨12, 15⟩ ⟨2, 3⟩ = none := rfl
