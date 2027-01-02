import Solver.Resource

/-! Negative soundness tests for dangling resource structure: a successor
block index that does not exist, a call to a callee key absent from the
tree, a key on the wrong side of a pivot, an entry block that never
arrives at height 0, and a `restore` with nothing saved must all be
rejected by `check`. Each rejection is paired with the untampered
structure, which is admitted. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (succ : List Nat := [])
    (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, succ, true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [] [0]

-- A successor naming a block that does not exist is rejected: `done`
-- finds no block at index 1.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [1] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- The same block returning in place, with no successor, is admitted.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [] [0]))
    (.leaf 1 goodLock)) = true := by decide
-- A call to a callee key absent from the tree has no summary and is
-- rejected, even though the caller itself is well formed.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 2] [] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- Calling the callee that is present, with peak to cover it, is admitted.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1] [] [0]))
    (.leaf 1 goodLock)) = true := by decide
-- A key placed on the wrong side of the pivot is unreachable: lookup
-- for 0 descends left and finds the leaf keyed 1, so the call fails.
example : check (.fork 1 (.leaf 1 (line ⟨0, 1, [0], []⟩ [.call 0] [] [0]))
    (.leaf 0 goodLock)) = false := by decide
-- The same keys on their own sides resolve and are admitted.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1] [] [0]))
    (.leaf 1 goodLock)) = true := by decide
-- An entry block whose arrivals never include height 0 is rejected.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [] [1]))
    (.leaf 1 goodLock)) = false := by decide
-- A function with no blocks at all has no entry block to admit.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 1, [0], []⟩, []⟩) (.leaf 1 goodLock)) = false := by decide
-- A `restore` with nothing saved in this invocation is rejected.
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.restore] [] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- Saving before restoring is admitted.
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.save, .restore] [] [0]))
    (.leaf 1 goodLock)) = true := by decide
