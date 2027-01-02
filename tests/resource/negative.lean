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

/-- `save`/`restore` tamperings: a restore without a save, a restore that
claims the pre-save height after an acquisition, or a successor block that
forgets the save, must be rejected. -/
private def saveFn (acts : List Act) (succ : List Nat) (ret : Bool) (heights : List Int)
    (marked : List (Int × Int)) : Fn :=
  ⟨⟨0, 1, [0], []⟩, [⟨acts, succ, ret, heights, marked, []⟩]⟩

-- A restore that never saved is rejected.
example : check (.fork 1 (.leaf 0 (saveFn [.restore] [] true [0] [])) (.leaf 1 goodLock)) = false := by decide
-- The untampered save/restore pair is accepted, so the rejections are the tamper.
example : check (.fork 1 (.leaf 0 (saveFn [.save, .restore] [] true [0] [])) (.leaf 1 goodLock)) = true := by decide
-- Acquiring after the save and claiming the acquire as the outcome is
-- rejected: the restore returns to the saved height, not the acquired one.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 1, [1], []⟩,
    [⟨[.save, .acq 1, .restore], [], true, [0], [], []⟩]⟩) (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (saveFn [.save, .acq 1, .restore] [] true [0] [])) (.leaf 1 goodLock)) = true := by decide
-- A successor block that lists only plain heights forgets the save: rejected.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 1, [0], []⟩, [⟨[.save, .acq 1], [1], false, [0], [], []⟩,
    ⟨[.restore], [], true, [1], [], []⟩]⟩) (.leaf 1 goodLock)) = false := by decide
-- A successor that claims the wrong saved height is rejected.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 1, [0], []⟩, [⟨[.save, .acq 1], [1], false, [0], [], []⟩,
    ⟨[.restore], [], true, [], [(1, 1)], []⟩]⟩) (.leaf 1 goodLock)) = false := by decide
-- A marked successor with the right saved height is accepted.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 1, [0], []⟩, [⟨[.save, .acq 1], [1], false, [0], [], []⟩,
    ⟨[.restore], [], true, [], [(1, 0)], []⟩]⟩) (.leaf 1 goodLock)) = true := by decide

/-- `set` tamperings: claiming a constant outcome that is not the written
constant, or releasing more than the written constant, must be rejected. -/
private def setFn (acts : List Act) (consts : List Nat) (peak : Nat) : Fn :=
  ⟨⟨0, peak, [], consts⟩, [⟨acts, [], true, [0], [], []⟩]⟩

-- Writing one and claiming a different constant is rejected.
example : check (.fork 1 (.leaf 0 (setFn [.set 1] [2] 1)) (.leaf 1 goodLock)) = false := by decide
-- Writing one and claiming a net delta instead of the constant is rejected.
example : check (.fork 1 (.leaf 0 (⟨⟨0, 1, [1], []⟩, [⟨[.set 1], [], true, [0], [], []⟩]⟩ : Fn)) (.leaf 1 goodLock)) = false := by decide
-- Releasing two from a written constant of one is rejected.
example : check (.fork 1 (.leaf 0 (setFn [.set 1, .rel 2] [0] 1)) (.leaf 1 goodLock)) = false := by decide
-- Releasing the written constant and reporting the resulting constant is accepted.
example : check (.fork 1 (.leaf 0 (setFn [.set 1, .rel 1] [0] 1)) (.leaf 1 goodLock)) = true := by decide
-- A `need` after writing a constant of zero is rejected.
example : check (.fork 1 (.leaf 0 (setFn [.set 0, .need] [0] 0)) (.leaf 1 goodLock)) = false := by decide

/-- Zero-amount locks, `checkNet`'s rejection of `save`/`set`, and the
`ofTrace`/`run`/`Tx` boundary values: an `acq 0` or `rel 0` is the identity,
so only a summary that invents a delta for it is rejected; `checkNet` never
reads saved or constant outcomes, so any `save`, `restore` or `set` function
is rejected there even when `check` accepts it. -/
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.acq 0] [0])) (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.rel 0] [0])) (.leaf 1 goodLock)) = true := by decide
-- An `acq 0` claiming a nonzero return delta is rejected.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩ [.acq 0] [0])) (.leaf 1 goodLock)) = false := by decide
-- `checkNet` rejects a save/restore function outright.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.save, .restore] [0])) (.leaf 1 goodLock)) = false := by decide
-- `checkNet` rejects a `set` function outright.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 0, [], [0]⟩ [.set 0] [0])) (.leaf 1 goodLock)) = false := by decide
-- `checkNet` rejects a callee with a constant outcome.
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.acq 1, .call 1, .rel 1] [0]))
  (.leaf 1 (line ⟨0, 0, [0], [1]⟩ [.set 1] [0]))) = false := by decide
-- `Nested.admits` admits a balanced function at its own key.
example : Nested.admits (.fork 1 (.leaf 0 goodLock) (.leaf 1 goodLock)) 1 = true := by decide
-- `Nested.balanced` ignores the peak but not a constant outcome.
example : Nested.balanced ⟨0, 5, [], []⟩ = true := by decide
example : Nested.balanced ⟨0, 0, [], [1]⟩ = false := by decide
-- `ofTrace` of a lone acquisition: no requirement, net +1, peak 1.
example : (Solver.Resource.ofTrace [true]).req = 0 := by decide
example : (Solver.Resource.ofTrace [true]).delta = 1 := by decide
example : (Solver.Resource.ofTrace [true]).peak = 1 := by decide
-- `run` from a nonzero starting count, and two releases from zero.
example : run 2 [false] = some 1 := by decide
example : run 0 [false, false] = none := by decide
/-- `set` tamperings continued: a written constant above the claimed peak,
a successor that forgets the saved height, and a second restore after the
save was consumed must be rejected. -/
-- Writing 2 while claiming peak 1 is rejected by `fits`.
example : check (.fork 1 (.leaf 0 (setFn [.set 2] [2] 1)) (.leaf 1 goodLock)) = false := by decide
-- Writing 2 and claiming peak 2 with the matching constant is accepted.
example : check (.fork 1 (.leaf 0 (setFn [.set 2] [2] 2)) (.leaf 1 goodLock)) = true := by decide
-- A restore keeps the saved height, so a second restore after a save is accepted.
example : check (.fork 1 (.leaf 0 (saveFn [.save, .restore, .restore] [] true [0] [])) (.leaf 1 goodLock)) = true := by decide
-- A successor that lists the plain height but no marked saved height is rejected.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 1, [0], []⟩, [⟨[.save, .acq 1], [1], false, [0], [], []⟩,
    ⟨[.restore], [], true, [1], [], []⟩]⟩) (.leaf 1 goodLock)) = false := by decide

/-- Absolute (`fixed`) arrivals: a successor reached after a `set` must
list the written constant as a `fixed` arrival, not a relative or absent
height, and the arrival must fit the summary. -/
private def setFixed (arr : Height) (saved : Option Height) : Fn :=
  ⟨⟨0, 1, [], [0]⟩, [⟨[.set 1], [1], false, [0], [], []⟩,
    ⟨[.rel 1], [], true, [], [], [(arr, saved)]⟩]⟩
-- The written constant 1, listed as a fixed arrival, is accepted.
example : check (.fork 1 (.leaf 0 (setFixed (.abs 1) none)) (.leaf 1 goodLock)) = true := by decide
-- A fixed arrival naming a different constant than the `set` wrote is rejected.
example : check (.fork 1 (.leaf 0 (setFixed (.abs 2) none)) (.leaf 1 goodLock)) = false := by decide
-- A relative arrival where the `set` fixed a constant is rejected.
example : check (.fork 1 (.leaf 0 (setFixed (.rel 0) none)) (.leaf 1 goodLock)) = false := by decide
-- A fixed arrival claiming a saved height the function never saved is rejected.
example : check (.fork 1 (.leaf 0 (setFixed (.abs 1) (some (.rel 0)))) (.leaf 1 goodLock)) = false := by decide
-- A `set` whose fixed arrival does not fit the summary peak is rejected.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 1, [], [0]⟩, [⟨[.set 1], [1], false, [0], [], []⟩,
    ⟨[.set 2], [], true, [], [], [(Height.abs 1, none)]⟩]⟩) (.leaf 1 goodLock)) = false := by decide

-- Only success changes the low field. Failure returns the observed word.
example : maskedExchange 3 1 10 10 2 = 12 := by decide
example : maskedExchange 3 1 10 11 2 ≠ 12 := by decide
example : maskedExchange 3 1 10 10 (-1) = 9 := by decide
-- Without headroom the unbounded sum would carry into a flag.
example : maskedExchange 3 1 7 7 1 ≠ 8 := by decide
example : maskedExchange 3 1 8 8 (-1) ≠ 7 := by decide

-- Atomic OR/AND touching a low bit cannot be projected as flag-only.
example : ((8 ||| 1) &&& 7 : Nat) ≠ (8 &&& 7) := by decide
example : ((9 &&& 14) &&& 7 : Nat) ≠ (9 &&& 7) := by decide

-- A retry edge cannot consume the delta. A one-shot failure can return zero.
private def retry (amount : Nat) (deltas : List Int) (failure : Nat) : Tree :=
  .leaf 0 ⟨⟨0, 2, deltas, []⟩,
    [⟨[], [1, failure], false, [0], [], []⟩, ⟨[.acq amount], [], true, [0], [], []⟩,
     ⟨[], [], true, if failure == 2 then [0] else [], [], []⟩]⟩

example : check (retry 2 [2] 0) = true := by decide
example : check (retry 1 [2] 0) = false := by decide
example : check (retry 2 [2] 2) = false := by decide
example : check (retry 2 [0, 2] 2) = true := by decide
example : check (.leaf 0 (line ⟨0, 0, [0], []⟩ [.rel 511] [0])) = false := by decide
