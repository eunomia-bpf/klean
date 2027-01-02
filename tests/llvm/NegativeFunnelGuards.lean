import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

/-! Negative soundness tests for the ReducedProduct checkers the other
negative suites do not pin: funnel shifts and group reversals (whose
interval hulls come from the interior of a count or from the
`mustOnes`/`mayOnes` masks, not from the endpoints alone), signed
branch guards (whose result is the hull of both sign halves, so a
`below` cut at `0` keeps the negative half and drops the positive
one), bit operations through `binary`, and the `compareSpan` /
`selectValue` / `truncateValue` / `zext` / `inferValue` gates. A
tampered count, flag, endpoint, or operand must reject or stay
unbounded, while the untampered operation at the same width is
accepted. Concrete fixed-input replays of the checkers, not unbounded
proofs: they pin the definitions that `binary_sound`,
`funnelBounds_sound`, `reversed_sound`, `signedGuard_sound`, and
`scalarTransfer_sound` lift. -/

-- `binary`: bit operations are decided from the masks, not the numeric
-- endpoints. On `[8,10]` the interior value `9` sets bit `0`, so `and`
-- with `1` can still be `1` and `xor` with `1` can reach `11`.
example : binary .and {} 8 ⟨8, 10⟩ ⟨1, 1⟩ = some (some ⟨0, 1⟩) := by decide +kernel
example : binary .and {} 8 ⟨8, 10⟩ ⟨1, 1⟩ ≠ some (some ⟨0, 0⟩) := by decide +kernel
example : binary .and {} 8 ⟨8, 10⟩ ⟨8, 8⟩ = some (some ⟨8, 8⟩) := by decide +kernel
example : binary .and {} 8 ⟨0, 0⟩ ⟨0, 255⟩ = some (some ⟨0, 0⟩) := by decide +kernel
example : binary .xor {} 8 ⟨8, 10⟩ ⟨1, 1⟩ = some (some ⟨8, 11⟩) := by decide +kernel
example : binary .xor {} 8 ⟨1, 1⟩ ⟨1, 1⟩ = some (some ⟨0, 0⟩) := by decide +kernel
example : binary .xor {} 8 ⟨1, 1⟩ ⟨2, 2⟩ = some (some ⟨3, 3⟩) := by decide +kernel
-- The same rejections fire through `inferValue`, and an unbound
-- operand rejects the whole instruction instead of reading as zero.
example : inferValue ⟨[("x", some ⟨8, 10⟩), ("y", some ⟨1, 1⟩)], none⟩
    (.binop .and {} 8 (.reg "x") (.reg "y")) = some (some ⟨0, 1⟩) := by decide +kernel
example : inferValue ⟨[("x", some ⟨8, 10⟩), ("y", some ⟨1, 1⟩)], none⟩
    (.binop .xor {} 8 (.reg "x") (.reg "y")) = some (some ⟨8, 11⟩) := by decide +kernel
example : inferValue ⟨[("x", some ⟨1, 1⟩)], none⟩
    (.binop .add {} 8 (.reg "x") (.reg "y")) = none := by decide +kernel
example : inferValue ⟨[("x", some ⟨1, 1⟩)], none⟩
    (.binop .add {} 8 (.reg "x") (.int 8 2)) = some (some ⟨3, 3⟩) := by decide +kernel

-- `Span.funnelBounds`: the count wraps at the width, so a count of `8`
-- on `i8` is the count `0`, and a count interval covering every
-- residue keeps the full word. The hull runs over the whole count
-- interval, not over its endpoints alone.
example : Span.funnelBounds true 8 ⟨1, 1⟩ ⟨2, 2⟩ ⟨0, 0⟩ = some ⟨1, 1⟩ := by decide +kernel
example : Span.funnelBounds false 8 ⟨1, 1⟩ ⟨2, 2⟩ ⟨0, 0⟩ = some ⟨2, 2⟩ := by decide +kernel
example : Span.funnelBounds true 8 ⟨1, 1⟩ ⟨2, 2⟩ ⟨1, 1⟩ = some ⟨2, 2⟩ := by decide +kernel
example : Span.funnelBounds true 8 ⟨1, 1⟩ ⟨2, 2⟩ ⟨8, 8⟩ = some ⟨1, 1⟩ := by decide +kernel
example : Span.funnelBounds true 8 ⟨1, 1⟩ ⟨2, 2⟩ ⟨0, 1⟩ = some ⟨1, 2⟩ := by decide +kernel
example : Span.funnelBounds true 8 ⟨0, 255⟩ ⟨0, 255⟩ ⟨0, 7⟩ = some ⟨0, 255⟩ := by decide +kernel
example : Span.funnelBounds true 8 ⟨0, 255⟩ ⟨0, 255⟩ ⟨0, 8⟩ = some ⟨0, 255⟩ := by decide +kernel
-- Through `scalarTransfer`: arity is exact, so a missing or surplus
-- count rejects, as does a poisoned count.
example : scalarTransfer [("x", some ⟨1, 1⟩), ("y", some ⟨2, 2⟩), ("n", some ⟨0, 0⟩)] 8
    (.funnelShift true) [.reg "x", .reg "y", .reg "n"] = some (some ⟨1, 1⟩) := by decide +kernel
example : scalarTransfer [("x", some ⟨1, 1⟩), ("y", some ⟨2, 2⟩), ("n", some ⟨1, 1⟩)] 8
    (.funnelShift true) [.reg "x", .reg "y", .reg "n"] = some (some ⟨2, 2⟩) := by decide +kernel
example : scalarTransfer [("x", some ⟨1, 1⟩), ("y", some ⟨2, 2⟩)] 8
    (.funnelShift true) [.reg "x", .reg "y"] = none := by decide +kernel
example : scalarTransfer [("x", some ⟨1, 1⟩), ("y", some ⟨2, 2⟩), ("n", some ⟨0, 0⟩)] 8
    (.funnelShift true) [.reg "x", .reg "y", .reg "n", .reg "x"] = none := by decide +kernel
example : scalarTransfer [("x", some ⟨1, 1⟩), ("y", some ⟨2, 2⟩), ("n", some ⟨0, 0⟩)] 8
    (.funnelShift true) [.reg "x", .reg "y", .poison] = none := by decide +kernel
example : scalarTransfer [("x", some ⟨0, 255⟩), ("y", some ⟨0, 255⟩), ("n", some ⟨0, 7⟩)] 8
    (.funnelShift true) [.reg "x", .reg "y", .reg "n"] = some (some ⟨0, 255⟩) := by decide +kernel

-- `Span.reversed`: reversal permutes `mustOnes`/`mayOnes`, so the
-- hull of `[8,10]` is `[16,208]`, not the endpoint-wise reversal
-- `[16,80]`; a full byte stays full, and a single byte group at
-- `w = 8` is the identity.
example : (⟨1, 1⟩ : Span).reversed 1 8 = ⟨128, 128⟩ := by decide +kernel
example : (⟨128, 128⟩ : Span).reversed 1 8 = ⟨1, 1⟩ := by decide +kernel
example : (⟨8, 10⟩ : Span).reversed 1 8 = ⟨16, 208⟩ := by decide +kernel
example : (⟨8, 10⟩ : Span).reversed 1 8 ≠ ⟨16, 80⟩ := by decide +kernel
example : (⟨0, 255⟩ : Span).reversed 1 8 = ⟨0, 255⟩ := by decide +kernel
example : (⟨0x12, 0x12⟩ : Span).reversed 8 2 = ⟨0x1200, 0x1200⟩ := by decide +kernel
example : (⟨0x12, 0x12⟩ : Span).reversed 8 1 = ⟨0x12, 0x12⟩ := by decide +kernel
example : scalarTransfer [("x", some ⟨0x12, 0x12⟩)] 16 (.reverse .bytes) [.reg "x"] =
    some (some ⟨0x1200, 0x1200⟩) := by decide +kernel
example : scalarTransfer [("x", some ⟨0x12, 0x12⟩)] 16 (.reverse .bits) [.reg "x"] =
    some (some ⟨0x4800, 0x4800⟩) := by decide +kernel
example : scalarTransfer [("x", some ⟨0, 255⟩)] 8 (.reverse .bits) [.reg "x"] =
    some (some ⟨0, 255⟩) := by decide +kernel
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.reverse .bits) [.reg "x", .reg "x"] =
    none := by decide +kernel
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.reverse .bits) [] = none := by decide +kernel

-- `Span.signedGuard`: the result is the hull of both sign halves, so
-- a `below` cut at `0` keeps the negative half `[128,255]` and drops
-- the positive one, and a cut at `127` keeps only the singleton
-- `127` on the negative side. A span already inside one half is
-- untouched, and a cut past every value keeps the whole span.
example : (⟨0, 255⟩ : Span).signedGuard 8 0 true = ⟨128, 255⟩ := by decide +kernel
example : (⟨0, 255⟩ : Span).signedGuard 8 0 false = ⟨0, 127⟩ := by decide +kernel
example : (⟨0, 127⟩ : Span).signedGuard 8 0 true = ⟨0, 127⟩ := by decide +kernel
example : (⟨128, 255⟩ : Span).signedGuard 8 0 true = ⟨128, 255⟩ := by decide +kernel
example : (⟨0, 255⟩ : Span).signedGuard 8 (-128) false = ⟨0, 255⟩ := by decide +kernel
example : (⟨0, 255⟩ : Span).signedGuard 8 127 true = ⟨0, 255⟩ := by decide +kernel
example : (⟨0, 255⟩ : Span).signedGuard 8 127 false = ⟨127, 127⟩ := by decide +kernel
example : (⟨0, 255⟩ : Span).signedGuard 8 127 false ≠ ⟨127, 255⟩ := by decide +kernel
example : (⟨100, 200⟩ : Span).signedGuard 8 0 true = ⟨128, 200⟩ := by decide +kernel
example : (⟨100, 200⟩ : Span).signedGuard 8 0 false = ⟨100, 127⟩ := by decide +kernel
-- `equalGuard` endpoints: the not-equal side removes exactly one
-- endpoint, and a singleton never empties.
example : (⟨3, 7⟩ : Span).equalGuard 3 false = ⟨4, 7⟩ := by decide +kernel
example : (⟨3, 7⟩ : Span).equalGuard 7 false = ⟨3, 6⟩ := by decide +kernel
example : (⟨3, 7⟩ : Span).equalGuard 4 false = ⟨3, 7⟩ := by decide +kernel
example : (⟨3, 3⟩ : Span).equalGuard 3 false = ⟨3, 3⟩ := by decide +kernel
example : (⟨3, 7⟩ : Span).equalGuard 3 true = ⟨3, 3⟩ := by decide +kernel

-- `compareSpan`: strict and non-strict predicates differ at a shared
-- endpoint, equal ranges prove neither equality nor inequality, and
-- pointer comparisons stay undecided. Unknown operands keep both
-- outcomes instead of defaulting to either side.
example : compareSpan .ult (.int 8) (some ⟨1, 4⟩) (some ⟨4, 9⟩) = ⟨0, 1⟩ := by decide +kernel
example : compareSpan .ule (.int 8) (some ⟨1, 4⟩) (some ⟨4, 9⟩) = ⟨1, 1⟩ := by decide +kernel
example : compareSpan .ugt (.int 8) (some ⟨1, 4⟩) (some ⟨4, 9⟩) = ⟨0, 0⟩ := by decide +kernel
example : compareSpan .eq (.int 8) (some ⟨4, 4⟩) (some ⟨4, 4⟩) = ⟨1, 1⟩ := by decide +kernel
example : compareSpan .ne (.int 8) (some ⟨4, 4⟩) (some ⟨4, 4⟩) = ⟨0, 0⟩ := by decide +kernel
example : compareSpan .eq (.int 8) (some ⟨1, 4⟩) (some ⟨1, 4⟩) = ⟨0, 1⟩ := by decide +kernel
example : compareSpan .slt (.int 8) (some ⟨128, 255⟩) (some ⟨0, 7⟩) = ⟨1, 1⟩ := by decide +kernel
example : compareSpan .sle (.int 8) (some ⟨0, 7⟩) (some ⟨128, 255⟩) = ⟨0, 0⟩ := by decide +kernel
example : compareSpan .sge (.int 8) (some ⟨127, 128⟩) (some ⟨0, 0⟩) = ⟨0, 1⟩ := by decide +kernel
example : compareSpan .ult .ptr (some ⟨2, 2⟩) (some ⟨3, 3⟩) = ⟨0, 1⟩ := by decide +kernel
example : compareSpan .eq (.int 8) none (some ⟨4, 4⟩) = ⟨0, 1⟩ := by decide +kernel
example : compareSpan .eq (.int 8) none none = ⟨0, 1⟩ := by decide +kernel
example : compareSpan .ult (.int 8) (some ⟨1, 4⟩) none = ⟨0, 1⟩ := by decide +kernel
example : inferValue ⟨[("x", some ⟨1, 4⟩), ("y", some ⟨4, 9⟩)], none⟩
    (.icmp .ult (.int 8) (.reg "x") (.reg "y")) = some (some ⟨0, 1⟩) := by decide +kernel
example : inferValue ⟨[("x", some ⟨1, 4⟩), ("y", some ⟨4, 9⟩)], none⟩
    (.icmp .ule (.int 8) (.reg "x") (.reg "y")) = some (some ⟨1, 1⟩) := by decide +kernel
example : inferValue ⟨[("x", some ⟨1, 1⟩)], none⟩
    (.icmp .ult (.int 8) (.reg "x") (.reg "y")) = none := by decide +kernel

-- `selectValue`: only a condition interval pinned to one side selects
-- that arm; an unknown condition joins both, and a rejected arm
-- rejects through the join instead of falling back to the other arm.
example : selectValue (some ⟨0, 0⟩) (some (some ⟨1, 1⟩)) (some (some ⟨2, 2⟩)) =
    some (some ⟨2, 2⟩) := by decide +kernel
example : selectValue (some ⟨1, 1⟩) (some (some ⟨1, 1⟩)) (some (some ⟨2, 2⟩)) =
    some (some ⟨1, 1⟩) := by decide +kernel
example : selectValue (some ⟨0, 1⟩) (some (some ⟨1, 1⟩)) (some (some ⟨2, 2⟩)) =
    some (some ⟨1, 2⟩) := by decide +kernel
example : selectValue none (some (some ⟨1, 1⟩)) (some (some ⟨2, 2⟩)) =
    some (some ⟨1, 2⟩) := by decide +kernel
example : selectValue (some ⟨0, 0⟩) none (some (some ⟨2, 2⟩)) =
    some (some ⟨2, 2⟩) := by decide +kernel
example : selectValue (some ⟨1, 1⟩) none (some (some ⟨2, 2⟩)) = none := by decide +kernel
example : selectValue (some ⟨0, 1⟩) none (some (some ⟨2, 2⟩)) = none := by decide +kernel
example : selectValue (some ⟨0, 0⟩) (some (some ⟨1, 1⟩)) none = none := by decide +kernel
example : inferValue ⟨[("c", some ⟨1, 1⟩), ("x", some ⟨1, 1⟩), ("y", some ⟨2, 2⟩)], none⟩
    (.select (.reg "c") (.i 8) (.reg "x") (.reg "y")) = some (some ⟨1, 1⟩) := by decide +kernel
example : inferValue ⟨[("c", some ⟨0, 1⟩), ("x", some ⟨1, 1⟩), ("y", some ⟨2, 2⟩)], none⟩
    (.select (.reg "c") (.i 8) (.reg "x") (.reg "y")) = some (some ⟨1, 2⟩) := by decide +kernel
example : inferValue ⟨[("c", some ⟨1, 1⟩), ("y", some ⟨2, 2⟩)], none⟩
    (.select (.reg "c") (.i 8) (.reg "x") (.reg "y")) = none := by decide +kernel

-- `truncateValue`: `nuw` and `nsw` are bounds, not hints. A span
-- crossing the destination width rejects under `nuw`, a span whose
-- sign half changes rejects under `nsw`, and an unflagged crossing
-- stays unbounded instead of guessing a value.
example : truncateValue 32 8 { nuw := true } ⟨0, 255⟩ = some (some ⟨0, 255⟩) := by decide +kernel
example : truncateValue 32 8 { nuw := true } ⟨0, 256⟩ = none := by decide +kernel
example : truncateValue 32 8 {} ⟨256, 511⟩ = some (some ⟨0, 255⟩) := by decide +kernel
example : truncateValue 32 8 { nuw := true } ⟨256, 511⟩ = none := by decide +kernel
example : truncateValue 32 8 { nsw := true } ⟨0, 127⟩ = some (some ⟨0, 127⟩) := by decide +kernel
example : truncateValue 32 8 { nsw := true } ⟨0, 128⟩ = none := by decide +kernel
example : truncateValue 32 8 { nsw := true } ⟨128, 255⟩ = none := by decide +kernel
example : truncateValue 32 8 { nsw := true } ⟨255, 255⟩ = none := by decide +kernel
example : inferValue ⟨[("x", some ⟨0, 511⟩)], none⟩
    (.trunc 32 8 (.reg "x") { nuw := true }) = none := by decide +kernel
example : inferValue ⟨[("x", some ⟨0, 511⟩)], none⟩
    (.trunc 32 8 (.reg "x") {}) = some (some ⟨0, 255⟩) := by decide +kernel
example : inferValue ⟨[("x", some ⟨0, 255⟩)], none⟩
    (.trunc 32 8 (.reg "x") {}) = some (some ⟨0, 255⟩) := by decide +kernel
-- `zext` with `nneg`: a value at the sign bit is not nonnegative, so
-- the transfer rejects; the unflagged form keeps the interval.
example : inferValue ⟨[("x", some ⟨0, 127⟩)], none⟩
    (.zext 8 32 (.reg "x") true) = some (some ⟨0, 127⟩) := by decide +kernel
example : inferValue ⟨[("x", some ⟨0, 128⟩)], none⟩
    (.zext 8 32 (.reg "x") true) = none := by decide +kernel
example : inferValue ⟨[("x", some ⟨0, 128⟩)], none⟩
    (.zext 8 32 (.reg "x") false) = some (some ⟨0, 128⟩) := by decide +kernel
example : inferValue ⟨[("x", some ⟨0, 127⟩)], none⟩
    (.zext 8 32 (.reg "y") true) = none := by decide +kernel
