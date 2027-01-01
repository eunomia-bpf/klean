import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

/-! Regressions for `Reduced.signExtend`. The transfer stays bounded only
while the whole source interval lies below the source sign bit; anything
touching or crossing it, and unbounded inputs, are left unbounded. -/

/-- Below the 8-bit sign bit: the interval passes through unchanged. -/
example : signExtend 8 32 (some ⟨0, 100⟩) = some ⟨0, 100⟩ := rfl

/-- At the last value below the sign bit. -/
example : signExtend 8 32 (some ⟨120, 127⟩) = some ⟨120, 127⟩ := rfl

/-- Above the sign bit: sign extension would produce negative values. -/
example : signExtend 8 32 (some ⟨128, 255⟩) = none := rfl

/-- Straddling the sign bit. -/
example : signExtend 8 32 (some ⟨120, 130⟩) = none := rfl

/-- An unbounded input stays unbounded. -/
example : signExtend 8 32 none = none := rfl

/-- Narrowing destination with the interval still below both sign bits. -/
example : signExtend 32 8 (some ⟨0, 100⟩) = some ⟨0, 100⟩ := rfl

/-- Narrowing destination whose interval crosses the 8-bit sign bit. -/
example : signExtend 32 8 (some ⟨0, 200⟩) = none := rfl

/-- Concrete containment: 100 sign-extended from 8 to 32 bits stays in
the transferred interval. -/
example : fit (mask 32 (signedOf 8 100)) (signExtend 8 32 (some ⟨0, 100⟩)) :=
  signExtend_sound (b := some ⟨0, 100⟩) ⟨Nat.zero_le _, Nat.le_refl _⟩ 8 32

/-- Concrete containment below the sign bit for a second point. -/
example : fit (mask 32 (signedOf 8 42)) (signExtend 8 32 (some ⟨40, 127⟩)) :=
  signExtend_sound (b := some ⟨40, 127⟩) ⟨by decide, by decide⟩ 8 32

/-- The transferred interval is not covered by a too-small claimed span. -/
example : covers (some (signExtend 8 32 (some ⟨0, 100⟩))) (some ⟨0, 99⟩) = false :=
  rfl

/-- The transferred interval is covered by its own span. -/
example : covers (some (signExtend 8 32 (some ⟨0, 100⟩))) (some ⟨0, 100⟩) = true :=
  rfl
