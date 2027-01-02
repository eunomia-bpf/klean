import Solver.Resource

/-! Negative soundness tests for nested-handler admission and `Tx` traces
that the main negative suites do not pin: a handler whose summary carries a
requirement, a nonzero delta, a constant outcome or no entry block is not
admitted, and a `run` from a height below the trace's requirement fails
even when the trace ends balanced. Each rejection is a kernel computation
paired with the untampered case. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

-- The untampered balanced handler is admitted; a requirement is not.
example : Nested.admits (.fork 1 (.leaf 0 goodLock) (.leaf 1 goodLock)) 0 = true := by decide
example : Nested.admits (.fork 1 (.leaf 0 (line ⟨1, 1, [0], []⟩ [.acq 1, .rel 1] [0]))
    (.leaf 1 goodLock)) 0 = false := by decide
-- A nonzero delta is not balanced, even with zero requirement.
example : Nested.admits (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩ [.acq 1] [0]))
    (.leaf 1 goodLock)) 0 = false := by decide
-- A constant outcome is not balanced, even with zero requirement and delta.
example : Nested.admits (.fork 1 (.leaf 0 (line ⟨0, 0, [], [1]⟩ [.set 1] [0]))
    (.leaf 1 goodLock)) 0 = false := by decide
-- A missing entry block is not admitted, even with a balanced summary.
example : Nested.admits (.fork 1 (.leaf 0 ⟨⟨0, 1, [0], []⟩, []⟩) (.leaf 1 goodLock)) 0 = false := by decide
-- A lookup for a pivot that is not in the table is not admitted.
example : Nested.admits (.fork 1 (.leaf 0 goodLock) (.leaf 1 goodLock)) 2 = false := by decide

-- `balanced` rejects each field on its own.
example : Nested.balanced ⟨0, 0, [0], []⟩ = true := by decide
example : Nested.balanced ⟨1, 0, [0], []⟩ = false := by decide
example : Nested.balanced ⟨0, 0, [1], []⟩ = false := by decide
example : Nested.balanced ⟨0, 0, [], [1]⟩ = false := by decide

-- A trace that dips below its start height fails from 0 but succeeds from 1;
-- the requirement, not the net delta, is what the start must cover.
example : run 0 [false, true] = none := by decide
example : run 1 [false, true] = some 1 := by decide
example : run 0 [true, false] = some 0 := by decide
-- A release-first trace with a second release needs start height 2.
example : run 1 [false, true, false, false] = none := by decide
example : run 2 [false, true, false, false] = some 0 := by decide
-- The requirement of a release-then-acquire trace is 1, not 0.
example : (Solver.Resource.ofTrace [false, true]).req = 1 := by decide
example : (Solver.Resource.ofTrace [false, true]).delta = 0 := by decide
-- A balanced trace is well-formed, and the trace itself carries the
-- requirement its first release needs. A release-only trace is also
-- well-formed: its requirement of 2 covers the delta, so the rejection
-- is at `run` from a start below that requirement (pinned above), not
-- at well-formedness. A tampered `Tx` whose delta exceeds its peak is
-- not well-formed at all.
example : Tx.WellFormed (Solver.Resource.ofTrace [false, true]) := by
  simp only [Solver.Resource.ofTrace, Tx.WellFormed]
  decide
example : Tx.WellFormed (Solver.Resource.ofTrace [false, false]) := by
  simp only [Solver.Resource.ofTrace, Tx.WellFormed]
  decide
example : ¬ Tx.WellFormed ⟨2, 2, 1⟩ := by simp [Tx.WellFormed]
