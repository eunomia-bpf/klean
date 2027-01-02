import Solver.Resource

/-! Negative soundness tests for `fixed` arrivals carrying a saved height:
a `set` followed by a `save` fixes both the present and the saved height
as constants, so a successor naming the wrong saved constant, a relative
height where a constant was saved, no saved height at all, or a present
height other than the written one must be rejected by `check`. -/

open Solver.Resource

private def goodLock : Fn := ⟨⟨0, 1, [0], []⟩, [⟨[.acq 1, .rel 1], [], true, [0], [], []⟩]⟩

/-- Fix the counter to 1, save it, then restore in the successor. Both
heights are constants, so the successor arrival is a `fixed` pair. -/
private def setSave (arr : Height × Option Height) : Fn :=
  ⟨⟨0, 1, [], [1]⟩, [⟨[.set 1, .save], [1], false, [0], [], []⟩,
    ⟨[.restore], [], true, [], [], [arr]⟩]⟩

-- The untampered arrival is accepted: present 1, saved 1.
example : check (.fork 1 (.leaf 0 (setSave ((.abs 1), some (.abs 1)))) (.leaf 1 goodLock))
    = true := by decide
-- Claiming the saved constant was 0 (the entry height) is rejected: the
-- save happened after the `set`, not before it.
example : check (.fork 1 (.leaf 0 (setSave ((.abs 1), some (.abs 0)))) (.leaf 1 goodLock))
    = false := by decide
-- A relative saved height where a constant was saved is rejected.
example : check (.fork 1 (.leaf 0 (setSave ((.abs 1), some (.rel 1)))) (.leaf 1 goodLock))
    = false := by decide
-- Forgetting the saved height entirely is rejected.
example : check (.fork 1 (.leaf 0 (setSave ((.abs 1), none))) (.leaf 1 goodLock))
    = false := by decide
-- A present height of 0, with a matching saved 0, still does not match
-- what the `set` wrote.
example : check (.fork 1 (.leaf 0 (setSave ((.abs 0), some (.abs 0)))) (.leaf 1 goodLock))
    = false := by decide
