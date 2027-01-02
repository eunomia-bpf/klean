import Solver.Llvm.ReducedProduct

/-! Negative soundness tests for the flag axes of `binary` the other negative
suites do not pin together: a flag that an operation ignores must not
reject it, a flag that applies must reject exactly the inputs that break
its promise, and `exact` on a division or shift rejects exactly when a
dropped bit is set. Each rejection is paired with the untampered form
of the same operation, so a gate that dropped a flag, honoured an inert
one, or widened the `exact` test breaks this file. These are concrete
fixed-input replays of the checker, not unbounded proofs: they pin the
definitions that `binary_sound`, `shiftOK` and `rangeOK` lift. -/

open Klean.Llvm Klean.Llvm.Reduced

-- Inert flags do not reject: `and`/`xor`/`or` never overflow, so an
-- `nsw`/`nuw`/`exact` claim on them is vacuous, not a bound. A gate
-- that tested the flags on these operations would reject the maximum
-- word for no reason.
example : binary .and { nsw := true } 8 ⟨255, 255⟩ ⟨255, 255⟩ =
    some (some ⟨255, 255⟩) := by decide +kernel
example : binary .and { nuw := true } 8 ⟨255, 255⟩ ⟨255, 255⟩ =
    some (some ⟨255, 255⟩) := by decide +kernel
example : binary .xor { nsw := true, nuw := true } 8 ⟨255, 255⟩ ⟨255, 255⟩ =
    some (some ⟨0, 0⟩) := by decide +kernel
example : binary .or { nsw := true } 8 ⟨255, 255⟩ ⟨255, 255⟩ =
    some (some ⟨255, 255⟩) := by decide +kernel
example : binary .and { exact := true } 8 ⟨255, 255⟩ ⟨255, 255⟩ =
    some (some ⟨255, 255⟩) := by decide +kernel
-- `disjoint` on a non-`or` operation is inert, and `exact` on `shl`
-- promises nothing the shift does not already guarantee.
example : binary .shl { disjoint := true } 8 ⟨1, 1⟩ ⟨1, 1⟩ =
    some (some ⟨2, 2⟩) := by decide +kernel
example : binary .udiv { disjoint := true } 8 ⟨5, 5⟩ ⟨2, 2⟩ =
    some (some ⟨2, 2⟩) := by decide +kernel
example : binary .udiv { nsw := true } 8 ⟨5, 5⟩ ⟨2, 2⟩ =
    some (some ⟨2, 2⟩) := by decide +kernel
example : binary .shl { exact := true } 8 ⟨1, 1⟩ ⟨1, 1⟩ =
    some (some ⟨2, 2⟩) := by decide +kernel
example : binary .mul { exact := true } 8 ⟨2, 2⟩ ⟨3, 3⟩ =
    some (some ⟨6, 6⟩) := by decide +kernel

-- Dual flags each keep their own rejection: `127 + 1` breaks only
-- `nsw` and `255 + 1` only `nuw`, so a gate that honoured just one of
-- the two flags accepts one of these tampered sums.
example : binary .add { nsw := true, nuw := true } 8 ⟨127, 127⟩ ⟨1, 1⟩ =
    none := by decide +kernel
example : binary .add { nsw := true, nuw := true } 8 ⟨255, 255⟩ ⟨1, 1⟩ =
    none := by decide +kernel
example : binary .add { nsw := true, nuw := true } 8 ⟨120, 120⟩ ⟨5, 5⟩ =
    some (some ⟨125, 125⟩) := by decide +kernel
example : binary .sub { nsw := true, nuw := true } 8 ⟨5, 5⟩ ⟨3, 3⟩ =
    some (some ⟨2, 2⟩) := by decide +kernel
-- A borrow is an unsigned event: `0 - 1` wraps but stays inside the
-- signed range, so `nsw` accepts what `nuw` rejects, and `128 - 1`
-- crosses the sign bit, so `nsw` rejects what the unflagged form wraps.
example : binary .sub { nsw := true } 8 ⟨0, 0⟩ ⟨1, 1⟩ =
    some (some ⟨255, 255⟩) := by decide +kernel
example : binary .sub { nuw := true } 8 ⟨5, 5⟩ ⟨3, 3⟩ =
    some (some ⟨2, 2⟩) := by decide +kernel
example : binary .sub { nsw := true } 8 ⟨128, 128⟩ ⟨1, 1⟩ = none := by decide +kernel
-- `(-1) * (-1) = 1` fits the signed range while `255 * 255` wraps
-- unsigned: `nsw` accepts what `nuw` rejects.
example : binary .mul { nsw := true } 8 ⟨255, 255⟩ ⟨255, 255⟩ =
    some (some ⟨1, 1⟩) := by decide +kernel
example : binary .mul { nuw := true } 8 ⟨255, 255⟩ ⟨255, 255⟩ = none := by decide +kernel
example : binary .mul { nsw := true, nuw := true } 8 ⟨2, 2⟩ ⟨2, 2⟩ =
    some (some ⟨4, 4⟩) := by decide +kernel
-- `16 * 16 = 256` overflows both signednesses at width 8.
example : binary .mul { nuw := true } 8 ⟨16, 16⟩ ⟨16, 16⟩ = none := by decide +kernel
example : binary .mul { nsw := true } 8 ⟨16, 16⟩ ⟨16, 16⟩ = none := by decide +kernel

-- Width 1 has a single sign bit: `1 + 1` overflows both signednesses,
-- so either flag rejects, while the unflagged form wraps to 0.
example : binary .add { nsw := true } 1 ⟨1, 1⟩ ⟨1, 1⟩ = none := by decide +kernel
example : binary .add { nuw := true } 1 ⟨1, 1⟩ ⟨1, 1⟩ = none := by decide +kernel
example : binary .add {} 1 ⟨1, 1⟩ ⟨1, 1⟩ = some (some ⟨0, 0⟩) := by decide +kernel

-- `shl` at the sign-bit boundary: `1 << 7` fits unsigned but sets the
-- sign bit, and `128 << 1` wraps unsigned but shifts a sign-bit value
-- by one bit into the signed range's floor.
example : binary .shl { nuw := true } 8 ⟨1, 1⟩ ⟨7, 7⟩ =
    some (some ⟨128, 128⟩) := by decide +kernel
example : binary .shl { nsw := true } 8 ⟨1, 1⟩ ⟨7, 7⟩ = none := by decide +kernel
example : binary .shl { nuw := true } 8 ⟨128, 128⟩ ⟨1, 1⟩ = none := by decide +kernel
example : binary .shl { nsw := true } 8 ⟨64, 64⟩ ⟨0, 0⟩ =
    some (some ⟨64, 64⟩) := by decide +kernel
example : binary .shl { nsw := true, nuw := true } 8 ⟨1, 1⟩ ⟨1, 1⟩ =
    some (some ⟨2, 2⟩) := by decide +kernel

-- `exact` on a quotient rejects when the division drops a bit, and
-- only then: `7 / 3` is inexact, `6 / 3` is exact, in both signednesses.
example : binary .udiv { exact := true } 8 ⟨7, 7⟩ ⟨3, 3⟩ = none := by decide +kernel
example : binary .udiv { exact := true } 8 ⟨6, 6⟩ ⟨3, 3⟩ =
    some (some ⟨2, 2⟩) := by decide +kernel
example : binary .sdiv { exact := true } 8 ⟨7, 7⟩ ⟨3, 3⟩ = none := by decide +kernel
example : binary .sdiv { exact := true } 8 ⟨6, 6⟩ ⟨3, 3⟩ =
    some (some ⟨2, 2⟩) := by decide +kernel
-- `exact` on a remainder promises nothing: the remainder is what is
-- kept, so both the inexact and the exact division keep a word.
example : binary .urem { exact := true } 8 ⟨7, 7⟩ ⟨3, 3⟩ =
    some (some ⟨1, 1⟩) := by decide +kernel
example : binary .urem { exact := true } 8 ⟨6, 6⟩ ⟨3, 3⟩ =
    some (some ⟨0, 0⟩) := by decide +kernel
example : binary .srem { exact := true } 8 ⟨7, 7⟩ ⟨3, 3⟩ =
    some (some ⟨1, 1⟩) := by decide +kernel
example : binary .srem { exact := true } 8 ⟨6, 6⟩ ⟨3, 3⟩ =
    some (some ⟨0, 0⟩) := by decide +kernel

-- `exact` on a shift rejects exactly when a dropped bit is set:
-- `3 >> 1` drops a 1, `2 >> 1` drops a 0, and `253` (-3) drops a 1
-- while `254` (-2) drops a 0. `255` (-1) keeps its value under `ashr`
-- but drops a set bit, so `exact` rejects it too.
example : binary .lshr { exact := true } 8 ⟨3, 3⟩ ⟨1, 1⟩ = none := by decide +kernel
example : binary .lshr { exact := true } 8 ⟨2, 2⟩ ⟨1, 1⟩ =
    some (some ⟨1, 1⟩) := by decide +kernel
example : binary .ashr { exact := true } 8 ⟨253, 253⟩ ⟨1, 1⟩ = none := by decide +kernel
example : binary .ashr { exact := true } 8 ⟨254, 254⟩ ⟨1, 1⟩ =
    some (some ⟨255, 255⟩) := by decide +kernel
example : binary .ashr { exact := true } 8 ⟨255, 255⟩ ⟨1, 1⟩ = none := by decide +kernel
example : binary .ashr { exact := true } 8 ⟨127, 127⟩ ⟨1, 1⟩ = none := by decide +kernel
example : binary .ashr {} 8 ⟨253, 253⟩ ⟨1, 1⟩ =
    some (some ⟨254, 254⟩) := by decide +kernel

-- The concrete replay agrees with the interval gate at the same
-- boundaries: a rejected interval is poison, an accepted one is the
-- wrapped word.
example : evalBinary .and { nsw := true } 8 (.word 255) (.word 255) =
    some (.word 255) := by decide
example : evalBinary .xor { nuw := true } 8 (.word 255) (.word 255) =
    some (.word 0) := by decide
example : evalBinary .udiv { exact := true } 8 (.word 7) (.word 3) =
    some .poison := by decide
example : evalBinary .udiv { exact := true } 8 (.word 6) (.word 3) =
    some (.word 2) := by decide
example : evalBinary .urem { exact := true } 8 (.word 7) (.word 3) =
    some (.word 1) := by decide
example : evalBinary .ashr { exact := true } 8 (.word 127) (.word 1) =
    some .poison := by decide
example : evalBinary .ashr { exact := true } 8 (.word 254) (.word 1) =
    some (.word 255) := by decide
example : evalBinary .add { nsw := true, nuw := true } 8 (.word 120) (.word 5) =
    some (.word 125) := by decide
example : evalBinary .add { nsw := true, nuw := true } 8 (.word 255) (.word 1) =
    some .poison := by decide
example : evalBinary .shl { nuw := true } 8 (.word 128) (.word 1) =
    some .poison := by decide
example : evalBinary .mul { nsw := true } 8 (.word 16) (.word 16) =
    some .poison := by decide
