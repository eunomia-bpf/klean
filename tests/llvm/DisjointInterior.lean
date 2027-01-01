import Solver.Llvm.ReducedProduct

open Klean.Llvm.Reduced

/-- On `[8,10]` the interior value `9` sets bit `1`, which neither
endpoint `8` nor `10` has. The endpoints alone do not reveal that bit. -/
example : Span.mayOnes ⟨8, 10⟩ = 11 := rfl
example : Span.mayOnes ⟨8, 8⟩ = 8 := rfl

/-- The interior bit makes `mayOnes` overlap the singleton `{1}`,
so disjointness cannot be certified from the spans. -/
example : Span.mayOnes ⟨8, 10⟩ &&& Span.mayOnes ⟨1, 1⟩ ≠ 0 := by decide

/-- Without a `disjoint` flag, plain `or` stays defined for any
operands, so the result is top (`some none`) rather than bottom. -/
example : binary .or {} 32 ⟨8, 10⟩ ⟨1, 1⟩ = some none := rfl

/-- With `disjoint` claimed but the interior bit overlapping,
the certificate branch is unavailable and the result is bottom. -/
example : binary .or { disjoint := true } 32 ⟨8, 10⟩ ⟨1, 1⟩ = none := rfl

/-- A genuinely disjoint mask yields the exact sum interval:
`8` never shares a bit with anything in `[2,3]`. -/
example : binary .or {} 32 ⟨8, 8⟩ ⟨2, 3⟩ = some (some ⟨10, 11⟩) := rfl

/-- Singleton case: two distinct one-bit values sum exactly. -/
example : binary .or {} 32 ⟨8, 8⟩ ⟨1, 1⟩ = some (some ⟨9, 9⟩) := rfl

/-- `[8,9]` itself sets bit `1` at `9`, so `mayOnes ⟨8, 9⟩ = 9`
overlaps `{1}` and the sum interval is not certified either. -/
example : binary .or {} 32 ⟨1, 1⟩ ⟨8, 9⟩ = some none := rfl
