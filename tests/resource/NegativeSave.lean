import Solver.Resource

/-! Negative soundness tests for saves at nonzero heights, `set` followed by
further actions, and call admission at a height the callee needs: the saved
height is the height at the `save`, not the arrival or the return height; a
`set` fixes the counter, so later actions move the constant, not the entry
offset; and a callee whose requirement or peak exceeds what the caller holds
at the call is rejected. Each rejection is a kernel computation paired with
the untampered case. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

/-- Save after one acquisition: the arrival is 1 and the saved height is
1, so the restore returns to 1 and the function reports delta 1. -/
private def saveNonzero (marked : List (Int × Int)) : Fn :=
  ⟨⟨0, 2, [1], []⟩, [⟨[.acq 1, .save], [1], false, [0], [], []⟩,
    ⟨[.restore], [], true, [], marked, []⟩]⟩

example : check (.fork 1 (.leaf 0 (saveNonzero [(1, 1)])) (.leaf 1 goodLock)) = true := by decide
/-- Claiming the saved height was the entry height 0 is rejected. -/
example : check (.fork 1 (.leaf 0 (saveNonzero [(1, 0)])) (.leaf 1 goodLock)) = false := by decide
/-- Claiming the arrival was the saved height is rejected: the successor
is reached at 1, not at 0. -/
example : check (.fork 1 (.leaf 0 (saveNonzero [(0, 1)])) (.leaf 1 goodLock)) = false := by decide

-- A `set` fixes the counter, so a following acquisition reports the
-- constant 2, not the entry offset 1.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [1]⟩ [.set 1] [0])) (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [2]⟩ [.set 1, .acq 1] [0])) (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [1]⟩ [.set 1, .acq 1] [0])) (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [2]⟩ [.set 1] [0])) (.leaf 1 goodLock)) = false := by decide
-- A `need` is satisfied by a written constant of 1 but not by 0.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [], [1]⟩ [.set 1, .need] [0])) (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [], [0]⟩ [.set 0, .need] [0])) (.leaf 1 goodLock)) = false := by decide

-- A callee requiring one is admitted only after the caller acquires one;
-- calling it first, at height 0, is rejected.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
  (.leaf 1 (line ⟨1, 0, [0], []⟩ [.need] [0]))) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1, .acq 1, .rel 1] [0]))
  (.leaf 1 (line ⟨1, 0, [0], []⟩ [.need] [0]))) = false := by decide
-- The callee's peak must fit under the caller's peak at the call height:
-- a peak-2 callee at height 1 needs a caller peak of 3, not 2.
example : check (.fork 1 (.leaf 0 (line ⟨0, 3, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
  (.leaf 1 (line ⟨0, 2, [0], []⟩ [.acq 2, .rel 2] [0]))) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
  (.leaf 1 (line ⟨0, 2, [0], []⟩ [.acq 2, .rel 2] [0]))) = false := by decide

-- A caller of a constant-outcome callee reports the constant, not a delta.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [], [1]⟩ [.call 1] [0]))
  (.leaf 1 (line ⟨0, 1, [], [1]⟩ [.set 1] [0]))) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1] [0]))
  (.leaf 1 (line ⟨0, 1, [], [1]⟩ [.set 1] [0]))) = false := by decide

-- `checkNet` rejects a `set` outright, even one followed by a release
-- that `check` accepts.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [], [0]⟩ [.set 1, .rel 1] [0]))
  (.leaf 1 goodLock)) = false := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 2, .rel 2] [0]))
  (.leaf 1 goodLock)) = true := by decide

-- `ofTrace` of a release, acquisition, release: requirement 1, net -1,
-- peak 0. `WellFormed` bounds the delta by the peak and the requirement.
example : (Solver.Resource.ofTrace [false, true, false]).req = 1 := by decide
example : (Solver.Resource.ofTrace [false, true, false]).peak = 0 := by decide
example : (Solver.Resource.ofTrace [false, true, false]).delta = -1 := by decide
example : run 0 [true, false, true, false] = some 0 := by decide
example : ¬ Tx.WellFormed ⟨0, 2, 1⟩ := by simp [Tx.WellFormed]
example : Tx.WellFormed ⟨0, 1, 1⟩ := by simp [Tx.WellFormed]
example : Tx.WellFormed ⟨2, -2, 1⟩ := by simp [Tx.WellFormed]
example : ¬ Tx.WellFormed ⟨2, 2, 1⟩ := by simp [Tx.WellFormed]
