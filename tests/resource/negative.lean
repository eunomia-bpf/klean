import Solver.Resource

/-! Negative soundness tests for the interprocedural counter checker: every
tampered summary, height, delta, callee or pivot must be rejected by
`check` (`= false`), never accepted as a balanced protocol. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]
private def goodTree : Tree := .fork 1 (.leaf 0 goodLock) (.leaf 1 goodLock)

/-- The untampered tree is accepted, so each rejection below is due to the
tampering alone. -/
example : check goodTree = true := by decide

/-- Claiming no requirement while releasing what was never acquired. -/
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [-1], []⟩ [.rel 1] [0])) (.leaf 1 goodLock)) = false := by decide
/-- Claiming balance while leaking the acquisition. -/
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1] [0])) (.leaf 1 goodLock)) = false := by decide
/-- Claiming a peak below the acquisition. -/
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.acq 1, .rel 1] [0])) (.leaf 1 goodLock)) = false := by decide
/-- A `need` at height zero without a requirement. -/
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.need] [0])) (.leaf 1 goodLock)) = false := by decide
/-- A `need` at height zero with a requirement of one but a missing delta. -/
example : check (.fork 1 (.leaf 0 (line ⟨1, 0, [], []⟩ [.need] [0])) (.leaf 1 goodLock)) = false := by decide
/-- A return height that no path reaches is rejected. -/
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩ [.acq 1, .rel 1] [0])) (.leaf 1 goodLock)) = false := by decide
/-- An entry height other than zero is rejected. -/
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [1])) (.leaf 1 goodLock)) = false := by decide
/-- An unknown callee is rejected. -/
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.call 7] [0])) (.leaf 1 goodLock)) = false := by decide
/-- Hiding a callee requirement behind the caller. -/
example : check (.fork 1 (.leaf 0 (line ⟨1, 0, [-1], []⟩ [.rel 1] [0]))
  (.leaf 1 (line ⟨0, 0, [0], []⟩ [.call 0] [0]))) = false := by decide
/-- A pivot that swaps the subtrees breaks lookup of the callee key. -/
private def dropFn : Fn := line ⟨1, 0, [-1], []⟩ [.rel 1] [0]
private def caller : Fn := line ⟨1, 1, [-1], []⟩ [.call 1] [0]
example : check (.fork 1 (.leaf 0 caller) (.leaf 1 dropFn)) = true := by decide
example : check (.fork 0 (.leaf 1 dropFn) (.leaf 0 caller)) = false := by decide
/-- Releasing more than was acquired is rejected. -/
example : check (.fork 1 (.leaf 0 (line ⟨1, 0, [-2], []⟩ [.rel 2] [0])) (.leaf 1 goodLock)) = false := by decide
/-- An acquisition with a delta that does not match the action is rejected. -/
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [1], []⟩ [.acq 2] [0])) (.leaf 1 goodLock)) = false := by decide
/-- A handler-shaped summary that is not balanced. -/
example : Nested.balanced (line ⟨0, 1, [1], []⟩ [.acq 1] [0]).sum = false := by decide
example : Nested.balanced (line ⟨1, 0, [-1], []⟩ [.rel 1] [0]).sum = false := by decide

/-- The raw trace checker rejects a release before any acquisition at zero. -/
example : run 0 [false, true] = none := by decide
/-- A second release at zero fails even after the count was raised. -/
example : run 1 [false, false] = none := by decide
/-- A well-formed trace is accepted, so the rejections above are the tamper. -/
example : run 1 [false, true] = some 1 := by decide
example : run 0 [true, false] = some 0 := by decide

-- `checkNet` accepts what `check` rejects (a peak below the acquisition is
-- unread by the net checker), but still rejects every underflow tampering.
example : checkNet (.fork 1 (.leaf 0 goodLock) (.leaf 1 goodLock)) = true := by decide
-- Peak below the acquisition: check rejects, checkNet accepts (peak unread).
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.acq 1, .rel 1] [0])) (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.acq 1, .rel 1] [0])) (.leaf 1 goodLock)) = false := by decide
-- Underflow still rejected by checkNet.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 0, [-1], []⟩ [.rel 1] [0])) (.leaf 1 goodLock)) = false := by decide
-- Release exceeding requirement rejected by checkNet.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 0, [-2], []⟩ [.rel 2] [0])) (.leaf 1 goodLock)) = false := by decide
-- A need at height zero rejected by checkNet.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.need] [0])) (.leaf 1 goodLock)) = false := by decide
-- A need after an acquisition accepted by checkNet.
example : checkNet (.fork 1 (.leaf 0 (line ⟨1, 1, [1], []⟩ [.acq 1, .need] [0])) (.leaf 1 goodLock)) = true := by decide
-- Unknown callee rejected by checkNet.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.call 7] [0])) (.leaf 1 goodLock)) = false := by decide
-- A callee that leaks (delta 1) with a caller claiming balance is rejected by checkNet.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 1, .call 1] [0]))
  (.leaf 1 (line ⟨0, 1, [1], []⟩ [.acq 1] [0]))) = false := by decide
-- Entry height not zero rejected by checkNet.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [1])) (.leaf 1 goodLock)) = false := by decide
-- A return delta not listed in the summary is rejected by checkNet.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩ [.acq 1, .rel 1] [0])) (.leaf 1 goodLock)) = false := by decide
-- Empty deltas with a returning block are rejected by checkNet (no height returns).
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 0, [], []⟩ [] [0])) (.leaf 1 goodLock)) = false := by decide
-- Empty deltas with a non-returning block are accepted by checkNet.
example : checkNet (.fork 1 (.leaf 0 ⟨⟨0, 0, [], []⟩, [⟨[], [], false, [0], [], []⟩]⟩) (.leaf 1 goodLock)) = true := by decide
-- Nested.admits: balanced summary with an entry block is admitted.
example : Nested.admits (.fork 1 (.leaf 0 goodLock) (.leaf 1 goodLock)) 0 = true := by decide
-- A leaking handler is not admitted.
example : Nested.admits (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩ [.acq 1] [0])) (.leaf 1 goodLock)) 0 = false := by decide
-- A handler requiring entry is not admitted.
example : Nested.admits (.fork 1 (.leaf 0 (line ⟨1, 0, [-1], []⟩ [.rel 1] [0])) (.leaf 1 goodLock)) 0 = false := by decide
-- An unknown handler is not admitted.
example : Nested.admits (.fork 1 (.leaf 0 goodLock) (.leaf 1 goodLock)) 7 = false := by decide
-- Nested.balanced: empty deltas are balanced only if req is zero.
example : Nested.balanced ⟨0, 0, [], []⟩ = true := by decide
example : Nested.balanced ⟨1, 0, [0], []⟩ = false := by decide
example : Nested.balanced ⟨0, 0, [1], []⟩ = false := by decide
-- Tx: ofTrace of a release-first trace requires one; seq with wrong peak is not WellFormed.
example : (Solver.Resource.ofTrace [false, true]).req = 1 := by decide
example : (Solver.Resource.ofTrace [true, false]).req = 0 := by decide
example : (Solver.Resource.ofTrace [true, false]).delta = 0 := by decide
example : (Solver.Resource.ofTrace [true, true, false]).peak = 2 := by decide
example : ¬ Tx.WellFormed ⟨0, 2, 1⟩ := by simp [Tx.WellFormed]
example : Tx.WellFormed ⟨0, 2, 2⟩ := by simp [Tx.WellFormed]
example : Tx.WellFormed ⟨1, -1, 0⟩ := by simp [Tx.WellFormed]
example : ¬ Tx.WellFormed ⟨0, -1, 0⟩ := by simp [Tx.WellFormed]
-- run: a release after two acquisitions leaves one.
example : run 0 [true, true, false] = some 1 := by decide
example : run 0 [true, false, false] = none := by decide
/-- A multi-block function: entry may release only after an acquisition, and
the successor's height list must name exactly the heights the entry can
arrive at. Both tamperings break `done`/`walk` reconciliation. -/
private def twoBlock (entryHeights : List Int) (succHeights : List Int) : Fn :=
  ⟨⟨0, 1, [0], []⟩, [⟨[.acq 1], [1], false, entryHeights, [], []⟩,
                  ⟨[.rel 1], [], true, succHeights, [], []⟩]⟩
example : check (.fork 1 (.leaf 0 (twoBlock [0] [1])) (.leaf 1 goodLock)) = true := by decide
/-- The successor never lists the height the entry reaches: rejected. -/
example : check (.fork 1 (.leaf 0 (twoBlock [0] [0])) (.leaf 1 goodLock)) = false := by decide
/-- The entry lists a second height its summary does not support: rejected. -/
example : check (.fork 1 (.leaf 0 (twoBlock [0, 1] [1])) (.leaf 1 goodLock)) = false := by decide
/-- Two leaves claiming the same key: the second function is still checked by
`checkPart`, and its release-at-zero summary is rejected. -/
example : check (.fork 1 (.leaf 0 goodLock) (.leaf 0 (line ⟨0, 0, [-1], []⟩ [.rel 1] [0]))) = false := by decide
/-- An acquisition with a delta below the amount is rejected. -/
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1] [0])) (.leaf 1 goodLock)) = false := by decide
/-- An acquisition whose peak is below the amount is rejected. -/
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [1], []⟩ [.acq 1] [0])) (.leaf 1 goodLock)) = false := by decide
/-- A release whose delta list omits the arrival height is rejected. -/
example : check (.fork 1 (.leaf 0 (line ⟨1, 0, [0], []⟩ [.rel 1] [0])) (.leaf 1 goodLock)) = false := by decide
/-- A `need` after an acquisition is satisfied; a `need` after a release
drops below the requirement and is rejected. -/
example : check (.fork 1 (.leaf 0 (line ⟨1, 1, [1], []⟩ [.acq 1, .need] [0])) (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨1, 1, [0], []⟩ [.rel 1, .need] [0])) (.leaf 1 goodLock)) = false := by decide
/-- A caller claiming balance while its callee honestly reports a net
acquisition is rejected: the call consumes the callee's real delta. -/
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [0], []⟩ [.acq 1, .call 1] [0]))
  (.leaf 1 (line ⟨0, 1, [1], []⟩ [.acq 1] [0]))) = false := by decide
/-- The raw trace rejects a release that drives the count below zero even
after an acquisition raised it. -/
example : run 0 [true, false, false] = none := by decide
example : run 0 [true, true, false, false] = some 0 := by decide
example : run 1 [false, true, false] = some 0 := by decide
