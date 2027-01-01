import Solver.EndToEnd.CallResource

/-! Acceptance and rejection of call-graph resource certificates. -/
open Klean.Flow Solver.EndToEnd.CallResource

/-- A root that takes a resource through a wrapper and releases it itself. -/
def root : Row :=
  { cfg := ⟨2, 0, [], [(1, "rel:guard"), (1, "ret")]⟩
    inv := #[some [], some ["guard"]], entry := [], post := []
    calls := [(0, 1, 1)], openEffects := 0 }

/-- Returns while holding what it acquired. -/
def wrapper : Row :=
  { cfg := ⟨1, 0, [], [(0, "acq:guard"), (0, "ret")]⟩
    inv := #[some []], entry := [], post := ["guard"]
    calls := [], openEffects := 0 }

/-- Direct recursion with a base case. -/
def recursive : Row :=
  { cfg := ⟨3, 0, [(0, 2)], [(2, "ret")]⟩
    inv := #[some [], none, some []], entry := [], post := []
    calls := [(0, 0, 2)], openEffects := 0 }

example : check [root, wrapper] = true := by decide

example : check [recursive] = true := by decide

/-- A caller that forgets the wrapper's holding is rejected. -/
example : check [{ root with inv := #[some [], some []] }, wrapper] = false := by decide

/-- A root that never releases is rejected at its return. -/
example : check [{ root with cfg := ⟨2, 0, [], [(1, "ret")]⟩ }, wrapper] = false := by
  decide

/-- A guard in a callee sees the holdings of its caller. -/
example : check
    [{ root with calls := [(0, 1, 1)] },
     { wrapper with cfg := ⟨1, 0, [], [(0, "ban:guard"), (0, "acq:guard"), (0, "ret")]⟩ }] =
    true := by decide

example : check
    [{ cfg := ⟨2, 0, [], [(0, "acq:guard"), (1, "rel:guard"), (1, "ret")]⟩
       inv := #[some [], some ["guard"]], entry := [], post := []
       calls := [(0, 1, 1)], openEffects := 0 },
     { cfg := ⟨1, 0, [], [(0, "ban:guard"), (0, "ret")]⟩
       inv := #[some ["guard"]], entry := ["guard"], post := ["guard"]
       calls := [], openEffects := 0 }] = false := by decide

/-- Unmodelled effects never pass. -/
example : check [{ wrapper with openEffects := 1 }] = false := by decide

/-- The move relation really enters and leaves the wrapper. -/
example : Move [root, wrapper] ⟨[⟨0, 0⟩], some []⟩ ⟨[⟨1, 0⟩, ⟨0, 1⟩], some []⟩ :=
  .call (r := root) (c := wrapper) rfl (by decide) rfl

example : Move [root, wrapper] ⟨[⟨1, 0⟩, ⟨0, 1⟩], some []⟩ ⟨[⟨0, 1⟩], some ["guard"]⟩ := by
  have moved := Move.ret (t := [root, wrapper]) (i := 1) (b := 0) (tail := [⟨0, 1⟩])
    (h := some []) (r := wrapper) rfl (by decide)
  have eff : after wrapper 0 (some []) = some ["guard"] := by decide
  rwa [eff] at moved
