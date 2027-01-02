import Solver.Resource

/-! Negative soundness tests for `call` admission that the other resource
suites do not pin: a callee's requirement must be met by the caller's
entry requirement plus the height present at the call, its peak must fit
in the caller's peak above that height, and the caller's summary must
claim exactly the callee's delta or constant outcome. Calling from a
height below the requirement, with a peak below height plus callee peak,
with a delta or constant the caller does not claim, or to a key the
table does not hold is rejected by `check` (and by `checkNet` where the
net delta is the only defect) even when the net delta looks balanced.
Each rejection is paired with the untampered call. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

-- The untampered call: the callee needs height 1 and returns net 0.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
    (.leaf 1 (line ⟨1, 1, [0], []⟩ [.acq 1, .rel 1] [0]))) = true := by decide
-- Calling before the acquisition meets the requirement from nowhere:
-- the entry height 0 is below the callee's requirement of 1.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨1, 1, [0], []⟩ [.acq 1, .rel 1] [0]))) = false := by decide
-- The caller's own requirement supplies the missing height: a caller
-- with `req` 1 may call a callee with `req` 1 at entry height 0.
example : check (.fork 1 (.leaf 0 (line ⟨1, 1, [1], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨1, 1, [1], []⟩ [.acq 1] [0]))) = true := by decide
-- The same call with `req` 0 rejects: the height the caller claims to
-- have at entry is what the admission reads.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨1, 1, [1], []⟩ [.acq 1] [0]))) = false := by decide

-- The peak is height plus callee peak, not the callee peak alone: from
-- height 1 a callee with peak 2 needs a caller peak of 3, not 2.
example : check (.fork 1 (.leaf 0 (line ⟨0, 3, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
    (.leaf 1 (line ⟨1, 2, [0], []⟩ [.acq 1, .rel 1] [0]))) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
    (.leaf 1 (line ⟨1, 2, [0], []⟩ [.acq 1, .rel 1] [0]))) = false := by decide
-- The same peak shortfall at entry height 0: a peak-1 callee needs a
-- caller peak of 1, and claiming 0 rejects.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]))) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]))) = false := by decide

-- The caller must claim the callee's delta: a callee that ends one
-- higher is rejected under a caller claiming net 0, accepted under 1.
example : check (.fork 1 (.leaf 0 (line ⟨1, 1, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨1, 1, [1], []⟩ [.acq 1] [0]))) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨1, 1, [1], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨1, 1, [1], []⟩ [.acq 1] [0]))) = true := by decide
-- `checkNet` reads the delta too, so the same unclaimed delta rejects
-- there; the claimed form is accepted.
example : checkNet (.fork 1 (.leaf 0 (line ⟨1, 1, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨1, 1, [1], []⟩ [.acq 1] [0]))) = false := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨1, 1, [1], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨1, 1, [1], []⟩ [.acq 1] [0]))) = true := by decide

-- A callee that fixes the counter at 1 must be claimed as a constant:
-- a caller claiming a delta of 0 rejects, a caller claiming the
-- constant is accepted.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [], [1]⟩ [.set 1] [0]))) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [], [1]⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [], [1]⟩ [.set 1] [0]))) = true := by decide

-- A call to a key the table does not hold has no summary to admit.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.call 7] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- A height above the requirement does not rescue a peak that omits the
-- callee's peak: acquiring twice, then calling a peak-2 callee from
-- height 2, needs a caller peak of 4, not 2.
example : check (.fork 1 (.leaf 0 (line ⟨0, 4, [1], []⟩ [.acq 2, .call 1, .rel 1] [0]))
    (.leaf 1 (line ⟨1, 2, [0], []⟩ [.acq 1, .rel 1] [0]))) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [1], []⟩ [.acq 2, .call 1, .rel 1] [0]))
    (.leaf 1 (line ⟨1, 2, [0], []⟩ [.acq 1, .rel 1] [0]))) = false := by decide
