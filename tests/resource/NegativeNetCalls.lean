import Solver.Resource

/-! Negative soundness tests for callee admission in the net-only
checker (`checkNet`): the caller must cover the callee's requirement
at the height actually reached and the callee's net change must land
in the caller's deltas. The other negative suites pin `checkNet` against
`set`/`save`/`restore`, constant outcomes, unknown callees, and
unclaimed callee deltas; these pin it against tampered callee
summaries, heights, and delta lists, plus the nested missing-callee
and still-owed-delta shapes those suites do not cover. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

-- A callee that needs nothing and changes nothing fits in a caller
-- with the same summary.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 0, [0], []⟩ [] [0]))) = true := by decide

-- The callee's requirement is charged against the height the caller
-- has reached: after one acquisition the requirement of one is met,
-- but a requirement of two is not, and neither is a requirement of
-- one at height zero.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
    (.leaf 1 (line ⟨1, 0, [0], []⟩ [] [0]))) = true := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
    (.leaf 1 (line ⟨2, 0, [0], []⟩ [] [0]))) = false := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1, .acq 1, .rel 1] [0]))
    (.leaf 1 (line ⟨1, 0, [0], []⟩ [] [0]))) = false := by decide

-- A callee's net change must land in the caller's deltas: the caller
-- that claims no change after calling a callee that acquires one is
-- rejected, and so is a caller claiming the change is still owed.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [1], []⟩ [.acq 1] [0]))) = true := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩ [.call 1, .rel 1] [0]))
    (.leaf 1 (line ⟨0, 1, [1], []⟩ [.acq 1] [0]))) = false := by decide

-- A callee that itself calls a missing function rejects its caller.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [0], []⟩ [.call 7] [0]))) = false := by decide

-- The entry block must list height 0: an empty-body callee whose
-- only entry height is 1 would otherwise succeed (its summary
-- claims both deltas the caller claims, and the walk ends at 1),
-- so only the `heights.contains 0` conjunct rejects it. Listing 0
-- as well accepts the same callee.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0, 1], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [0, 1], []⟩ [] [1]))) = false := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0, 1], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [0, 1], []⟩ [] [0, 1]))) = true := by decide
