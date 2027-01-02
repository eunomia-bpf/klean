import Solver.Resource

/-! Negative soundness tests for the `Height` bounds the other negative
suites do not pin: `Height.fits` must bound a relative arrival by the
summary peak and a constant arrival by `req + peak`, and `Height.admits`
must bound a callee's requirement and peak against the height actually
available. Each boundary is pinned on both sides, so an off-by-one in
either bound breaks this file. -/

open Solver.Resource

-- A summary with requirement 1 and peak 3: relative arrivals run to 3,
-- constant arrivals to 4.
private def s : Summary := ⟨1, 3, [0], []⟩

-- A relative arrival at the peak fits; one past it does not.
example : Height.fits s (.rel 3) = true := by decide
example : Height.fits s (.rel 4) = false := by decide
-- A negative relative arrival always fits: every permitted entry value
-- stays at or below the peak.
example : Height.fits s (.rel (-2)) = true := by decide
-- A constant arrival at `req + peak` fits; one past it does not, since
-- the entry value may be as low as `req`.
example : Height.fits s (.abs 4) = true := by decide
example : Height.fits s (.abs 5) = false := by decide
example : Height.fits s (.abs 0) = true := by decide

-- `Height.shift` keeps a constant arrival nonnegative and a relative
-- arrival signed: shifting a constant down past zero clamps to 0.
example : Height.shift (.abs 1) (-2) = .abs 0 := by decide
example : Height.shift (.abs 1) (-1) = .abs 0 := by decide
example : Height.shift (.abs 1) 2 = .abs 3 := by decide
example : Height.shift (.rel 1) (-2) = .rel (-1) := by decide

-- A callee needing 2 and peaking at 1 fits at relative height 1
-- (1 + 1 >= 2, 1 + 1 <= 3) but not at relative height 0, where the
-- requirement falls short.
example : Height.admits s ⟨2, 1, [0], []⟩ (.rel 1) = true := by decide
example : Height.admits s ⟨2, 1, [0], []⟩ (.rel 0) = false := by decide
-- A callee peaking at 3 fits at relative height 0 (0 + 3 <= 3) but
-- not at relative height 1, where its peak overruns the summary peak.
example : Height.admits s ⟨0, 3, [0], []⟩ (.rel 0) = true := by decide
example : Height.admits s ⟨0, 3, [0], []⟩ (.rel 1) = false := by decide
-- A zero-requirement, zero-peak callee fits at any relative height.
example : Height.admits s ⟨0, 0, [0], []⟩ (.rel 3) = true := by decide

-- A constant arrival admits a callee only when the constant itself
-- covers the requirement and leaves room for the peak.
example : Height.admits s ⟨2, 1, [0], []⟩ (.abs 2) = true := by decide
example : Height.admits s ⟨2, 1, [0], []⟩ (.abs 1) = false := by decide
example : Height.admits s ⟨0, 4, [0], []⟩ (.abs 0) = true := by decide
example : Height.admits s ⟨0, 4, [0], []⟩ (.abs 1) = false := by decide
-- The constant bound is `req + peak` (4), not `peak` (3): a callee
-- peaking at 4 fits at constant 0 even though 4 exceeds the peak.
example : Height.admits s ⟨1, 3, [0], []⟩ (.abs 1) = true := by decide
example : Height.admits s ⟨1, 3, [0], []⟩ (.abs 0) = false := by decide
