import Solver.Resource

/-! Negative soundness tests for callee admission at a call height that
the other resource negative suites do not pin together: the callee's
requirement and peak are checked against the height at the call, not
against the caller's peak or entry, and the caller's outcome must be
the callee's delta (or constant), not the caller's own claim. Each
rejection is a kernel computation paired with the untampered call. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

-- A callee requiring 1 and peaking at 1 is admitted at height 1
-- under a caller peak of 2, but the same call under a caller peak of
-- 1 is rejected: the callee's peak rides on the call height.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
    (.leaf 1 (line ⟨1, 1, [0], []⟩ [.acq 1, .rel 1] [0]))) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
    (.leaf 1 (line ⟨1, 1, [0], []⟩ [.acq 1, .rel 1] [0]))) = false := by decide
-- Calling at height 0 does not satisfy a requirement of 1, even
-- though the caller acquires one immediately afterwards.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1, .acq 1, .rel 1] [0]))
    (.leaf 1 (line ⟨1, 1, [0], []⟩ [.acq 1, .rel 1] [0]))) = false := by decide
-- A requirement-only callee (peak 0) fits at height 1 under a
-- caller peak of 1: the peak test uses the callee's peak, not its
-- requirement.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
    (.leaf 1 (line ⟨1, 0, [0], []⟩ [.need] [0]))) = true := by decide
-- A requirement of 2 is not met by one acquisition, even with a
-- caller peak of 2; two acquisitions meet it.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
    (.leaf 1 (line ⟨2, 0, [0], []⟩ [.need, .need] [0]))) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 2, .call 1, .rel 2] [0]))
    (.leaf 1 (line ⟨2, 0, [0], []⟩ [.need, .need] [0]))) = true := by decide

-- A leaking callee (delta -1) passes only when the caller's
-- requirement covers the release and the caller's delta is -1.
example : check (.fork 1 (.leaf 0 (line ⟨1, 1, [-1], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨1, 0, [-1], []⟩ [.rel 1] [0]))) = true := by decide
-- Claiming delta 0 for a leaking callee is rejected, as is a
-- caller requirement of 0 that cannot cover the release.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨1, 0, [-1], []⟩ [.rel 1] [0]))) = false := by decide
-- A callee that acquires one (delta +1) passes only when the caller
-- claims +1; claiming balance hides the leak.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [1], []⟩ [.acq 1] [0]))) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [1], []⟩ [.acq 1] [0]))) = false := by decide

-- After a `set 1`, a requirement-1 callee is admitted and the
-- caller returns the constant 1; a requirement-2 callee is rejected
-- even with a caller peak of 2, since the set fixed the height.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [], [1]⟩ [.set 1, .call 1] [0]))
    (.leaf 1 (line ⟨1, 0, [0], []⟩ [.need] [0]))) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [1]⟩ [.set 1, .call 1] [0]))
    (.leaf 1 (line ⟨2, 0, [0], []⟩ [.need, .need] [0]))) = false := by decide
-- The net-only checker still rejects a leaking callee when the
-- caller's delta hides it, and accepts the matching delta.
example : checkNet (.fork 1 (.leaf 0 (line ⟨1, 1, [-1], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨1, 0, [-1], []⟩ [.rel 1] [0]))) = true := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨1, 0, [-1], []⟩ [.rel 1] [0]))) = false := by decide
