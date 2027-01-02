import Solver.Resource

/-! Negative soundness tests for constant (`set`) arrivals and for the
net-only checker: a successor that claims the wrong constant height, kind,
peak or outcome must be rejected by `check`, and `save`/`restore`/`set` and
constant-outcome callees must be rejected by `checkNet`, which tracks no
saved or constant heights. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

/-- A function that fixes the counter to 1 in its entry block, then releases
one from the constant arrival in its successor. `consts` lists the returning
outcome after the release. -/
private def setSucc (consts : List Nat) (peak : Nat) (arr : Height)
    (acts : List Act) : Fn :=
  ⟨⟨0, peak, [], consts⟩, [⟨[.set 1], [1], false, [0], [], []⟩,
    ⟨acts, [], true, [], [], [(arr, none)]⟩]⟩

-- The untampered form is accepted: the release leaves the constant 0.
example : check (.fork 1 (.leaf 0 (setSucc [0] 1 (.abs 1) [.rel 1])) (.leaf 1 goodLock))
    = true := by decide
-- A `need` at the written constant is satisfied, and the outcome stays 1.
example : check (.fork 1 (.leaf 0 (setSucc [1] 1 (.abs 1) [.need])) (.leaf 1 goodLock))
    = true := by decide
-- Claiming the written constant itself as the returning outcome is rejected:
-- the release moves the outcome to 0.
example : check (.fork 1 (.leaf 0 (setSucc [1] 1 (.abs 1) [.rel 1])) (.leaf 1 goodLock))
    = false := by decide
-- A successor claiming a different constant arrival is rejected.
example : check (.fork 1 (.leaf 0 (setSucc [0] 1 (.abs 2) [.rel 1])) (.leaf 1 goodLock))
    = false := by decide
-- Claiming a relative arrival where the `set` fixed a constant is rejected.
example : check (.fork 1 (.leaf 0 (setSucc [0] 1 (.rel 1) [.rel 1])) (.leaf 1 goodLock))
    = false := by decide
-- Releasing more than the written constant is rejected.
example : check (.fork 1 (.leaf 0 (setSucc [0] 1 (.abs 1) [.rel 2])) (.leaf 1 goodLock))
    = false := by decide
-- Arriving at the constant 0 cannot release one.
example : check (.fork 1 (.leaf 0 (setSucc [0] 1 (.abs 0) [.rel 1])) (.leaf 1 goodLock))
    = false := by decide
-- A peak below the written constant is rejected.
example : check (.fork 1 (.leaf 0 (setSucc [0] 0 (.abs 1) [.rel 1])) (.leaf 1 goodLock))
    = false := by decide

-- `checkNet` tracks no saved heights: a save/restore pair is rejected even
-- though `check` accepts it.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.save, .restore] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- `checkNet` tracks no constant outcomes: a `set` is rejected.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [], [1]⟩ [.set 1] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- A caller of a constant-outcome callee is rejected by `checkNet`.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [], [1]⟩ [.set 1] [0]))) = false := by decide
-- The plain lock still passes the net checker.
example : checkNet (.leaf 0 goodLock) = true := by decide

-- A function with a constant outcome is not a balanced handler.
example : Nested.admits (.fork 1 (.leaf 0 (line ⟨0, 1, [], [1]⟩ [.set 1] [0]))
    (.leaf 1 goodLock)) 0 = false := by decide
example : Nested.admits (.fork 1 (.leaf 0 goodLock) (.leaf 1 goodLock)) 0 = true := by decide
