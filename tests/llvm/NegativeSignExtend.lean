import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

/-! Negative soundness tests for the sign-extension transfer and the
`covers` / `fit` checks it feeds. The positive suite pins intervals
strictly below the sign bit and intervals wholly above it; here the
boundaries themselves are tampered: an upper end sitting exactly on a
sign bit, a destination width that binds before the source width, an
unbounded source claimed by a finite destination, and a value above
the sign bit claimed to fit the nonnegative interval it would leave.
Each rejection is paired with the untampered case at the same widths. -/

-- `hi` exactly on the source sign bit is refused: the test is strict,
-- so 128 does not pass for an 8-bit source even though 127 does.
example : signExtend 8 32 (some ⟨0, 128⟩) = none := rfl
example : signExtend 8 32 (some ⟨0, 127⟩) = some ⟨0, 127⟩ := rfl
example : signExtend 8 32 (some ⟨127, 127⟩) = some ⟨127, 127⟩ := rfl
example : signExtend 8 32 (some ⟨128, 128⟩) = none := rfl

-- The destination sign bit binds before the source one: widening
-- 32 to 64 still refuses an interval reaching `2 ^ 31`.
example : signExtend 32 64 (some ⟨0, 2 ^ 31⟩) = none := rfl
example : signExtend 32 64 (some ⟨0, 2 ^ 31 - 1⟩) = some ⟨0, 2 ^ 31 - 1⟩ := rfl
-- Narrowing 16 to 8: the source test passes, the destination one fails.
example : signExtend 16 8 (some ⟨0, 200⟩) = none := rfl
example : signExtend 16 8 (some ⟨0, 127⟩) = some ⟨0, 127⟩ := rfl
-- A zero-width destination has no room above its (empty) sign bit.
example : signExtend 8 0 (some ⟨0, 1⟩) = none := rfl
example : signExtend 8 0 (some ⟨0, 0⟩) = some ⟨0, 0⟩ := rfl

-- `covers` refuses an unbounded source for a finite destination, in
-- both unbounded forms, and refuses a destination whose low end is
-- raised above the source low end.
example : covers none (some ⟨0, 100⟩) = false := rfl
example : covers (some none) (some ⟨0, 100⟩) = false := rfl
example : covers none none = false := rfl
example : covers (some (some ⟨0, 100⟩)) (some ⟨1, 100⟩) = false := rfl
-- Widening either end, or covering by the unbounded bound, is accepted.
example : covers (some (some ⟨0, 100⟩)) (some ⟨0, 101⟩) = true := rfl
example : covers (some (some ⟨0, 100⟩)) none = true := rfl
example : covers (some none) none = true := rfl

-- A value above the transferred interval does not fit it, on either
-- side of the interval.
example : ¬ fit 128 (signExtend 8 32 (some ⟨0, 100⟩)) := by
  rw [show signExtend 8 32 (some ⟨0, 100⟩) = some ⟨0, 100⟩ from rfl]
  simp only [fit, Span.has]; decide
example : ¬ fit 200 (signExtend 8 32 (some ⟨0, 100⟩)) := by
  rw [show signExtend 8 32 (some ⟨0, 100⟩) = some ⟨0, 100⟩ from rfl]
  simp only [fit, Span.has]; decide
-- A sign-extended value above the source sign bit leaves the
-- nonnegative interval entirely: `signedOf 8 200 = -56`, masked to
-- `2 ^ 32 - 56`, which the `⟨0, 127⟩` transfer must not claim.
example : ¬ fit (mask 32 (signedOf 8 200)) (signExtend 8 32 (some ⟨0, 127⟩)) := by
  rw [show signExtend 8 32 (some ⟨0, 127⟩) = some ⟨0, 127⟩ from rfl]
  simp only [fit, Span.has]; decide
example : ¬ fit (mask 32 (signedOf 8 128)) (signExtend 8 32 (some ⟨0, 127⟩)) := by
  rw [show signExtend 8 32 (some ⟨0, 127⟩) = some ⟨0, 127⟩ from rfl]
  simp only [fit, Span.has]; decide
-- The untampered values below the sign bit do fit the same transfer.
example : fit (mask 32 (signedOf 8 42)) (signExtend 8 32 (some ⟨0, 127⟩)) :=
  signExtend_sound (b := some ⟨0, 127⟩) ⟨by decide, by decide⟩ 8 32
example : fit (mask 32 (signedOf 8 127)) (signExtend 8 32 (some ⟨0, 127⟩)) :=
  signExtend_sound (b := some ⟨0, 127⟩) ⟨by decide, by decide⟩ 8 32

-- The sign-bit split `signedOf` encodes, at the widths the transfer
-- guards: only values strictly below `2 ^ (w - 1)` stay nonnegative.
example : signedOf 8 127 = 127 := rfl
example : signedOf 8 128 = -128 := rfl
example : signedOf 8 255 = -1 := rfl
example : signedOf 8 0 = 0 := rfl
example : signedOf 1 0 = 0 := rfl
example : signedOf 1 1 = -1 := rfl
example : signedOf 32 (2 ^ 31) = -(2 ^ 31 : Int) := rfl
example : signedOf 32 (2 ^ 31 - 1) = 2 ^ 31 - 1 := rfl
