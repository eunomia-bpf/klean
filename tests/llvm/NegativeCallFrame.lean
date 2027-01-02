import Solver.Flow.CallFrame

/-! Negative soundness tests for `Solver.EndToEnd.CallFrame.check`, the
graph-level checker that closes a set of mutually recursive functions under
call: every body must be effect-free and silent, and every call target must
stay inside the proposed set. `tests/calls/Resource.lean` pins the
per-row resource checker; nothing pinned this graph closure, although
`preserve` is consumed under a `check g n = true` hypothesis. Each rejection
is paired with the untampered graph at the same size. -/

open Klean.Flow Solver.EndToEnd.CallFrame

private def silentBody (calls : List Nat) : Body :=
  ⟨⟨1, 0, [], [(0, "ret")]⟩, 0, calls⟩

example : check [silentBody []] 1 = true := by decide +kernel
example : check [] 0 = true := by decide +kernel
example : check [silentBody [0]] 1 = true := by decide +kernel
example : check [silentBody [], silentBody [0, 1]] 2 = true := by decide +kernel

-- The proposed set size must match the graph: a spare index would admit a
-- call to a body that has no row, and a missing row leaves a call open.
example : check [silentBody []] 2 = false := by decide +kernel
example : check [silentBody []] 0 = false := by decide +kernel
example : check [] 1 = false := by decide +kernel
example : check [silentBody [], silentBody []] 1 = false := by decide +kernel

-- An open effect may fail the resource interpreter; it is never a silent
-- return, so a body carrying one breaks the closure.
example : check [⟨⟨1, 0, [], [(0, "ret")]⟩, 1, []⟩] 1 = false := by decide +kernel
example : check [silentBody [], ⟨⟨1, 0, [], [(0, "ret")]⟩, 2, []⟩] 2 = false := by
  decide +kernel

-- A body that does anything other than return is not silent: an acquire, a
-- release, or any neutral action leaves the activation in a state the
-- closure cannot account for.
example : check [⟨⟨1, 0, [], [(0, "acq:guard")]⟩, 0, []⟩] 1 = false := by
  decide +kernel
example : check [⟨⟨1, 0, [], [(0, "rel:guard")]⟩, 0, []⟩] 1 = false := by
  decide +kernel
example : check [⟨⟨1, 0, [], [(0, "noop"), (0, "ret")]⟩, 0, []⟩] 1 = false := by
  decide +kernel

-- A call target outside the proposed set escapes the closure, even when
-- every body in the set is silent.
example : check [silentBody [1]] 1 = false := by decide +kernel
example : check [silentBody [], silentBody [2]] 2 = false := by decide +kernel
example : check [silentBody [0, 1]] 1 = false := by decide +kernel
