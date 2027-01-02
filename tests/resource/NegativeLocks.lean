import Solver.Resource

/-! Negative soundness tests for lock amounts and saved heights the main
negative suite does not pin: multi-amount acquisitions and releases whose
peak or requirement falls short, a successor that misnames the saved height
after two acquisitions, and `Tx` boundary values where the requirement and
the peak jointly rule out a tampered delta. Each rejection is a kernel
computation paired with the untampered case. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

-- Acquiring two with a peak of one is rejected: the peak must cover the
-- amount, not merely exceed zero. Claiming delta 2 instead of the net 0
-- is rejected even with the peak fixed.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [2], []⟩ [.acq 2, .rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [2], []⟩ [.acq 2, .rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 2, .rel 2] [0]))
    (.leaf 1 goodLock)) = true := by decide
-- Releasing two against a requirement of one is rejected even though the
-- net delta looks balanced.
example : check (.fork 1 (.leaf 0 (line ⟨1, 0, [-2], []⟩ [.rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨2, 0, [-2], []⟩ [.rel 2] [0]))
    (.leaf 1 goodLock)) = true := by decide
-- `checkNet` still reads the requirement, so the shortfall is rejected
-- there too; it also rejects a delta that omits the net-zero return.
example : checkNet (.fork 1 (.leaf 0 (line ⟨1, 0, [-2], []⟩ [.rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [2], []⟩ [.acq 2, .rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 2, .rel 2] [0]))
    (.leaf 1 goodLock)) = true := by decide
-- A `need` after a release from an entry height of zero fails: the
-- requirement is checked against the present height, not the peak.
example : check (.fork 1 (.leaf 0 (line ⟨1, 1, [0], []⟩ [.rel 1, .need] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨1, 1, [1], []⟩ [.acq 1, .need] [0]))
    (.leaf 1 goodLock)) = true := by decide

/-- A save, two acquisitions, then a restore in the successor block. The
successor must name the arrival height 2 and the saved height 0. -/
private def saveTwo (marked : List (Int × Int)) : Fn :=
  ⟨⟨0, 2, [0], []⟩, [⟨[.save, .acq 1, .acq 1], [1], false, [0], [], []⟩,
    ⟨[.restore], [], true, [], marked, []⟩]⟩

-- The untampered marked arrival is accepted.
example : check (.fork 1 (.leaf 0 (saveTwo [(2, 0)])) (.leaf 1 goodLock)) = true := by decide
-- Claiming the saved height was 1 (the height after one acquisition)
-- is rejected: the save happened before any acquisition.
example : check (.fork 1 (.leaf 0 (saveTwo [(2, 1)])) (.leaf 1 goodLock)) = false := by decide
-- A marked arrival naming only the saved height, not the arrival, is rejected.
example : check (.fork 1 (.leaf 0 (saveTwo [(0, 0)])) (.leaf 1 goodLock)) = false := by decide
-- A plain-height arrival forgets the save entirely.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 2, [0], []⟩,
    [⟨[.save, .acq 1, .acq 1], [2], false, [0], [], []⟩,
     ⟨[.restore], [], true, [2], [], []⟩]⟩) (.leaf 1 goodLock)) = false := by decide
-- A high peak does not rescue a handler that leaks.
example : Nested.admits (.fork 1 (.leaf 0 (line ⟨0, 5, [1], []⟩ [.acq 1] [0]))
    (.leaf 1 goodLock)) 0 = false := by decide
-- `Tx` boundary values: the delta must fit the peak and the requirement
-- must cover the negative part of the delta.
example : Tx.WellFormed ⟨0, 1, 1⟩ := by simp [Tx.WellFormed]
example : ¬ Tx.WellFormed ⟨0, 1, 0⟩ := by simp [Tx.WellFormed]
example : ¬ Tx.WellFormed ⟨0, -1, 0⟩ := by simp [Tx.WellFormed]
example : Tx.WellFormed ⟨1, -1, 0⟩ := by simp [Tx.WellFormed]
