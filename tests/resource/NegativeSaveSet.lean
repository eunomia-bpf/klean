import Solver.Resource

/-! Negative soundness tests for `save`/`set` interactions the main
negative suites do not pin: a second `save` overwrites the first, so a
`restore` after it returns to the later height; a `set` followed by a
`save` fixes both the present and the saved height as constants, so a
successor naming either one relatively is rejected; a `set` without a
`save` has nothing to restore; and `checkNet`, which tracks neither
saved nor constant outcomes, rejects even a balanced `save`. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

private def saveFn (acts : List Act) (succ : List Nat) (ret : Bool) (heights : List Int)
    (marked : List (Int × Int)) : Fn :=
  ⟨⟨0, 1, [0], []⟩, [⟨acts, succ, ret, heights, marked, []⟩]⟩

-- A second `save` overwrites the first: `save, acq 1, save, restore`
-- ends at the height after the acquisition (delta 1), not at entry.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 1, [1], []⟩,
    [⟨[.save, .acq 1, .save, .restore], [], true, [0], [], []⟩]⟩) (.leaf 1 goodLock))
    = true := by decide
-- Claiming the first save survived the second is rejected.
example : check (.fork 1 (.leaf 0 (saveFn [.save, .acq 1, .save, .restore] [] true [0] []))
    (.leaf 1 goodLock)) = false := by decide
-- A single `save` before the acquisition still returns to entry.
example : check (.fork 1 (.leaf 0 (saveFn [.save, .acq 1, .restore] [] true [0] []))
    (.leaf 1 goodLock)) = true := by decide

/-- Fix the counter to 1, save it, then restore in the successor. -/
private def setSave (arr : Height × Option Height) : Fn :=
  ⟨⟨0, 1, [], [1]⟩, [⟨[.set 1, .save], [1], false, [0], [], []⟩,
    ⟨[.restore], [], true, [], [], [arr]⟩]⟩

-- The untampered arrival is accepted: present 1, saved 1, both constant.
example : check (.fork 1 (.leaf 0 (setSave ((.abs 1), some (.abs 1)))) (.leaf 1 goodLock))
    = true := by decide
-- A relative saved height where a constant was saved is rejected.
example : check (.fork 1 (.leaf 0 (setSave ((.abs 1), some (.rel 1)))) (.leaf 1 goodLock))
    = false := by decide
-- A relative present height where the `set` fixed a constant is rejected.
example : check (.fork 1 (.leaf 0 (setSave ((.rel 1), some (.abs 1)))) (.leaf 1 goodLock))
    = false := by decide

-- A `set` without a `save` has nothing to restore: rejected even when
-- the summary names the constant the `set` wrote.
example : check (.fork 1 (.leaf 0 (⟨⟨0, 1, [], [1]⟩,
    [⟨[.set 1, .restore], [], true, [0], [], []⟩]⟩ : Fn)) (.leaf 1 goodLock))
    = false := by decide

-- `set 1, save, acq 1, restore` returns to the constant 1, not to the
-- height after the acquisition.
example : check (.fork 1 (.leaf 0 (⟨⟨0, 2, [], [1]⟩,
    [⟨[.set 1, .save, .acq 1, .restore], [], true, [0], [], []⟩]⟩ : Fn)) (.leaf 1 goodLock))
    = true := by decide
example : check (.fork 1 (.leaf 0 (⟨⟨0, 2, [], [2]⟩,
    [⟨[.set 1, .save, .acq 1, .restore], [], true, [0], [], []⟩]⟩ : Fn)) (.leaf 1 goodLock))
    = false := by decide

-- `checkNet` tracks no saved heights: a balanced `save` is rejected
-- there even though `check` accepts the same function.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.save, .acq 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide
