import Solver.Llvm.ReducedProduct

open Klean.Llvm.Reduced

/-- On `[8,10]` the interior value `9` sets bit `1`, which neither
endpoint `8` nor `10` has. The endpoints alone do not reveal that bit. -/
example : Span.mayOnes ⟨8, 10⟩ = 11 := rfl
example : Span.mayOnes ⟨8, 8⟩ = 8 := rfl

/-- The interior bit makes `mayOnes` overlap the singleton `{1}`,
so disjointness cannot be certified from the spans. -/
example : Span.mayOnes ⟨8, 10⟩ &&& Span.mayOnes ⟨1, 1⟩ ≠ 0 := by decide

/-- Plain OR sets the low bit even for the interior value 9. -/
example : binary .or {} 32 ⟨8, 10⟩ ⟨1, 1⟩ = some (some ⟨9, 11⟩) := rfl

/-- With `disjoint` claimed but the interior bit overlapping,
the certificate branch is unavailable and the result is bottom. -/
example : binary .or { disjoint := true } 32 ⟨8, 10⟩ ⟨1, 1⟩ = none := rfl

/-- A genuinely disjoint mask yields the exact sum interval:
`8` never shares a bit with anything in `[2,3]`. -/
example : binary .or {} 32 ⟨8, 8⟩ ⟨2, 3⟩ = some (some ⟨10, 11⟩) := rfl

/-- Singleton case: two distinct one-bit values sum exactly. -/
example : binary .or {} 32 ⟨8, 8⟩ ⟨1, 1⟩ = some (some ⟨9, 9⟩) := rfl

/-- Reversing the operands preserves the mask. Here both possible
inputs yield 9, even though adding 1 to 9 would give 10. -/
example : binary .or {} 32 ⟨1, 1⟩ ⟨8, 9⟩ = some (some ⟨9, 9⟩) := rfl

/-- Endpoints 9 and 11 share the low bit, but 10 clears it. -/
example : binary .and {} 8 ⟨9, 11⟩ ⟨1, 1⟩ = some (some ⟨0, 1⟩) := rfl
example : binary .xor {} 8 ⟨9, 11⟩ ⟨8, 8⟩ = some (some ⟨0, 3⟩) := rfl
