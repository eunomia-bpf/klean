import Solver.Resource

/-! Negative soundness tests for entry heights, unsaved restores,
constant `set` outcomes and successor arrivals the main negative
suites do not pin: a function whose first block does not admit
height 0 is rejected whatever other heights it admits, `restore`
without a `save` is rejected, a `set` whose constant is missing from
`consts` or exceeds `req + peak` is rejected, a successor block
entered at a height its arrival list does not name is rejected, and a
call to a callee whose peak the caller cannot cover is rejected. Each
rejection is a kernel computation paired with the untampered case. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def leaf1 (f : Fn) : Tree := .leaf 1 f

-- The entry block must admit height 0: admitting only 1, or no
-- height at all, is rejected even when the body itself is sound.
example : check (leaf1 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [1])) = false := by decide
example : check (leaf1 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [])) = false := by decide
example : check (leaf1 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0])) = true := by decide
-- An extra admitted height must itself walk: entering at height 1
-- and acquiring 1 would reach height 2, past the peak of 1, so
-- admitting 1 alongside 0 is rejected too.
example : check (leaf1 (line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0, 1])) = false := by decide

-- `restore` with no `save` in this invocation is rejected: there is
-- no saved height to return to.
example : check (leaf1 (line ⟨0, 0, [0], []⟩ [.restore] [0])) = false := by decide
-- A save followed by a restore at the saved height is accepted.
example : check (leaf1 (line ⟨0, 0, [0], []⟩ [.save, .restore] [0])) = true := by decide

-- A `set` must declare its constant in `consts` and fit within
-- `req + peak`: an undeclared constant and a constant past the
-- bound are both rejected.
example : check (leaf1 (line ⟨0, 1, [0], []⟩ [.set 1] [0])) = false := by decide
example : check (leaf1 (line ⟨0, 1, [0], [1]⟩ [.set 2] [0])) = false := by decide
example : check (leaf1 (line ⟨0, 1, [0], [1]⟩ [.set 1] [0])) = true := by decide
-- A `set` to 0 followed by `need` is rejected: the constant height
-- is 0, not the peak. The same `need` after `set` to 1 is accepted.
example : check (leaf1 (line ⟨0, 0, [0], [0]⟩ [.set 0, .need] [0])) = false := by decide
example : check (leaf1 (line ⟨0, 1, [0], [1]⟩ [.set 1, .need] [0])) = true := by decide

-- A successor block is entered at the height the predecessor leaves:
-- after `acq 1` the arrival must be 1, not 0 or 2.
private def twoBlock (arr : Int) : Fn := ⟨⟨0, 1, [0], []⟩,
  [⟨[.acq 1], [1], false, [0], [], []⟩, ⟨[.rel 1], [], true, [arr], [], []⟩]⟩
example : check (leaf1 (twoBlock 1)) = true := by decide
example : check (leaf1 (twoBlock 0)) = false := by decide
example : check (leaf1 (twoBlock 2)) = false := by decide

-- A call to a callee whose peak exceeds the caller's peak is
-- rejected, even when the delta the caller declares matches.
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [1], []⟩ [.acq 1] [0]))) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩ [.call 1] [0]))
    (.leaf 1 (line ⟨0, 1, [1], []⟩ [.acq 1] [0]))) = true := by decide
