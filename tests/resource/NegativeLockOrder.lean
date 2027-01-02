import Solver.Resource

/-! Negative soundness tests for lock acquisition order that the other
negative suites do not pin: `acq`/`rel` amounts are checked (see
`NegativeLocks`), but the *order* of operations against the entry
height and the summary's `req`/`peak`/`deltas` is a separate axis. A
release before the matching acquisition, a `need` before any lock, a
callee call below its requirement, or a peak that omits the nesting
depth must be rejected even when the net delta looks balanced. Each
rejection is paired with the untampered order. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

-- Release before acquire is rejected even with the net delta zero and
-- a peak that covers the (never held) lock: the requirement is checked
-- at the height present when the release runs, not at the end.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.rel 1, .acq 1] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.rel 1, .acq 1] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨1, 1, [0], []⟩ [.acq 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide

-- A `need` at height zero is rejected even when a lock is acquired
-- later in the same block: the requirement is present-tense.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.need, .acq 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .need, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide

-- A callee call is rejected below the callee's requirement and above
-- the caller's peak, even when the net delta balances. The callee
-- here needs one lock held on entry and releases it (delta -1), so
-- the caller acquires, calls, and nets zero.
private def needyCallee : Fn := line ⟨1, 1, [-1], []⟩ [.rel 1] [0]
private def callerWith (peak : Nat) (deltas : List Int) (acts : List Act) : Fn :=
  line ⟨0, peak, deltas, []⟩ acts [0]
example : check (.fork 1 (.leaf 0 (callerWith 2 [0] [.acq 1, .call 1]))
    (.leaf 1 needyCallee)) = true := by decide
example : check (.fork 1 (.leaf 0 (callerWith 2 [0] [.call 1, .acq 1]))
    (.leaf 1 needyCallee)) = false := by decide
-- Peak 2 does not cover the nested acquisition: the caller holds one
-- and the callee's peak of 2 sits on top of that held lock. Peak 3
-- covers both, and the caller nets +2 for the two acquisitions.
private def grabCallee : Fn := line ⟨1, 2, [1], []⟩ [.acq 1] [0]
example : check (.fork 1 (.leaf 0 (callerWith 2 [2] [.acq 1, .call 1]))
    (.leaf 1 grabCallee)) = false := by decide
example : check (.fork 1 (.leaf 0 (callerWith 3 [2] [.acq 1, .call 1]))
    (.leaf 1 grabCallee)) = true := by decide

-- The summary's `deltas` must name the net outcome of the order: a
-- block that acquires twice and releases once nets +1, not 0, and a
-- summary claiming 0 with a peak of 1 rejects on the peak as well.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩ [.acq 1, .acq 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [1], []⟩ [.acq 1, .acq 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 1, .acq 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = false := by decide

-- The same release-first tampering is rejected by the net checker,
-- which drops peak comparisons but keeps requirements.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.rel 1, .acq 1] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨1, 1, [0], []⟩ [.acq 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide
