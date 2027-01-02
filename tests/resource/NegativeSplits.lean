import Solver.Resource

/-! Negative soundness tests for `Correlated.checkSplits` admission the
other resource suites do not pin: a split that renames its entry
block, claims an entry fact, drops an origin entry, points at a
successor the original block does not have, or names a function the
table does not hold must be rejected, and the untampered split of the
same function is accepted. Each rejection is a kernel computation
paired with that acceptance, so a change that relaxes any of the
admission checks breaks this file. -/

open Solver.Resource

/-- The original graph: value 0 guards the acquisition in block 1 and
the release in block 3. Blocks 1 to 4 are the true side, 5 to 6 the
false side, in the split graph below. -/
def copies : Fn :=
  ⟨⟨0, 1, [0], []⟩,
    [⟨[], [1, 5], false, [0], [], []⟩, ⟨[.acq 1], [2], false, [0], [], []⟩, ⟨[], [3], false, [1], [], []⟩,
     ⟨[.rel 1], [4], false, [1], [], []⟩, ⟨[], [], true, [0], [], []⟩, ⟨[], [6], false, [0], [], []⟩,
     ⟨[], [], true, [0], [], []⟩]⟩

/-- The split original: block 2 defines nothing, so the outcome of
value 0 survives into both arms. -/
def flagged (defs : List Nat) : Correlated.GFn :=
  [⟨[], [], [(1, some (0, true)), (2, some (0, false))], false⟩,
   ⟨[.acq 1], [], [(2, none)], false⟩,
   ⟨[], defs, [(3, some (0, true)), (4, some (0, false))], false⟩,
   ⟨[.rel 1], [], [(4, none)], false⟩, ⟨[], [], [], true⟩]

def origin : List (Nat × Correlated.Facts) :=
  [(0, []), (1, [(0, true)]), (2, [(0, true)]), (3, [(0, true)]), (4, []),
   (2, [(0, false)]), (4, [])]

def splitOf (defs : List Nat) : Correlated.Split := ⟨0, flagged defs, origin⟩

-- The untampered split is accepted, and the function itself checks.
example : check (.leaf 0 copies) = true := by decide
example : Correlated.checkSplits (.leaf 0 copies) [splitOf []] = true := by decide
example : Correlated.checkSplit copies (⟨0, flagged [], origin⟩ : Correlated.Split) = true :=
  by decide

-- A copy claiming a different original block than its own position
-- (block 1 renamed to block 2) is rejected.
example : Correlated.checkSplits (.leaf 0 copies)
    [⟨0, flagged [], origin.set 1 (2, [(0, true)])⟩] = false := by decide
-- A copy claiming no fact at all, where the arm established one, is
-- rejected: the known facts must be carried, not dropped.
example : Correlated.checkSplits (.leaf 0 copies)
    [⟨0, flagged [], origin.set 1 (1, [])⟩] = false := by decide
-- An entry copy claiming a fact no arm established is rejected: the
-- entry origin must be empty.
example : Correlated.checkSplits (.leaf 0 copies)
    [⟨0, flagged [], origin.set 0 (0, [(0, true)])⟩] = false := by decide
-- A false-side copy claiming the true outcome is rejected, the same
-- tamper `checkSplit` pins for block 5.
example : Correlated.checkSplits (.leaf 0 copies)
    [⟨0, flagged [], origin.set 5 (2, [(0, true)])⟩] = false := by decide
-- Dropping the last origin entry leaves block 6 unaccounted: rejected.
example : Correlated.checkSplits (.leaf 0 copies)
    [⟨0, flagged [], origin.dropLast⟩] = false := by decide
-- An original block that defines the guarded value forgets it, so the
-- arms it drops return and the split is rejected.
example : Correlated.checkSplits (.leaf 0 copies) [splitOf [0]] = false := by decide
-- An original successor the split copy does not name (block 0's
-- false arm retargeted from block 2 to block 3) is rejected.
def flaggedBadSucc : Correlated.GFn :=
  [⟨[], [], [(1, some (0, true)), (3, some (0, false))], false⟩,
   ⟨[.acq 1], [], [(2, none)], false⟩,
   ⟨[], [], [(3, some (0, true)), (4, some (0, false))], false⟩,
   ⟨[.rel 1], [], [(4, none)], false⟩, ⟨[], [], [], true⟩]
example : Correlated.checkSplits (.leaf 0 copies) [⟨0, flaggedBadSucc, origin⟩] = false :=
  by decide
-- A split naming a function the table does not hold is rejected, and
-- adding such a split to an otherwise accepted list still rejects.
example : Correlated.checkSplits (.leaf 0 copies) [⟨1, flagged [], origin⟩] = false :=
  by decide
example : Correlated.checkSplits (.leaf 0 copies) [splitOf [], ⟨7, flagged [], origin⟩] = false :=
  by decide
