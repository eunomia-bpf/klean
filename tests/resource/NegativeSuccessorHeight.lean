import Solver.Resource

/-! Negative soundness tests for successor arrival heights: a block
that acquires a lock must hand its successor the height *after* the
acquisition, not the entry height, and the function's peak must cover
the acquisition. A successor naming the pre-acquisition height, or
listing no heights at all, or a peak below the acquired amount, is
rejected by `check` even though the lock is balanced. Each rejection is
paired with the successor naming the post-acquisition height, so the
failure is attributable to the arrival height or peak, not to the
lock shape. -/

open Solver.Resource

private def goodLock : Solver.Resource.Fn :=
  ⟨⟨0, 1, [0], []⟩, [⟨[.acq 1, .rel 1], [], true, [0], [], []⟩]⟩

/-- Acquire `n` in the entry block, then release `n` from a successor
that claims arrival height `arr` under a peak of `peak`. -/
private def acquireThenRelease (n peak arr : Nat) : Solver.Resource.Fn :=
  ⟨⟨0, peak, [0], []⟩,
    [⟨[.acq n], [1], false, [0], [], []⟩,
     ⟨[.rel n], [], true, [arr], [], []⟩]⟩

-- The untampered successor names the height after acquiring one.
example : check (.fork 1 (.leaf 0 (acquireThenRelease 1 1 1))
    (.leaf 1 goodLock)) = true := by decide
-- Claiming the pre-acquisition height 0 is rejected: the successor is
-- reached only after the acquisition.
example : check (.fork 1 (.leaf 0 (acquireThenRelease 1 1 0))
    (.leaf 1 goodLock)) = false := by decide
-- A successor listing no arrival heights at all is rejected: the
-- release has no height to release from.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 1, [0], []⟩,
    [⟨[.acq 1], [1], false, [0], [], []⟩, ⟨[.rel 1], [], true, [], [], []⟩]⟩)
    (.leaf 1 goodLock)) = false := by decide
-- Acquiring two needs a peak of two: a peak of one rejects the
-- successor naming the correct arrival height 2.
example : check (.fork 1 (.leaf 0 (acquireThenRelease 2 1 2))
    (.leaf 1 goodLock)) = false := by decide
-- The same amount-2 lock is admitted once the peak covers it, and
-- still rejects the pre-acquisition arrival height 1.
example : check (.fork 1 (.leaf 0 (acquireThenRelease 2 2 2))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (acquireThenRelease 2 2 1))
    (.leaf 1 goodLock)) = false := by decide
