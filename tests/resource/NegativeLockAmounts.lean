import Solver.Resource

/-! Negative soundness tests for `acq`/`rel` amounts that the other
negative suites do not pin: order and peak are covered elsewhere, but
the amount itself is a separate axis. Acquiring and releasing two must
peak at two and net zero, acquiring two and releasing one must net
`+1`, releasing more than was acquired must reject even when the
claimed delta balances, and a zero-amount lock is a no-op. Each
rejection is paired with the untampered amount and summary. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

-- Acquiring two then releasing two nets zero, but only with a peak of
-- two: a peak of one does not cover the double acquisition.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 2, .rel 2] [0]))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 2, .rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- The same balanced pair claiming a nonzero delta is rejected.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [2], []⟩ [.acq 2, .rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide

-- Acquiring two and releasing one nets `+1`, not zero.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [1], []⟩ [.acq 2, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 2, .rel 1] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- The mirror: releasing two after acquiring one rejects even with a
-- delta of `-1` that matches the arithmetic, because the release
-- needs two locks held at the moment it runs.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [-1], []⟩ [.acq 1, .rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide

-- Zero-amount locks move nothing and need no peak.
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.acq 0, .rel 0] [0]))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.rel 0] [0]))
    (.leaf 1 goodLock)) = true := by decide
-- A zero acquisition does not satisfy a `need` afterwards.
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.acq 0, .need] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .need, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide

-- A callee needing two locks held on entry runs after a double
-- acquisition, and only when the caller's peak covers the entry
-- height plus the callee's requirement.
private def needyTwo : Fn := line ⟨2, 0, [-2], []⟩ [.rel 2] [0]
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 2, .call 1] [0]))
    (.leaf 1 needyTwo)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 2, .call 1] [0]))
    (.leaf 1 needyTwo)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 1, .call 1] [0]))
    (.leaf 1 needyTwo)) = false := by decide

-- The entry height must include 0: a block that only claims entry at
-- height 1 is not an entry block, and claiming both heights rejects
-- because height 1 does not return through the net-zero delta.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [1]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0, 1]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide

-- The net checker keeps the amount requirements too.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 1, .rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 2, [1], []⟩ [.acq 2, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide
