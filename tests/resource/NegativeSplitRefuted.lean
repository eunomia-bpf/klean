import Solver.Resource

/-! Negative soundness tests for the `refuted` arm-dropping path of
`Correlated.checkSplit`, which no other resource suite pins: a split
copy whose entry facts refute one arm of its original block needs no
successor standing for that arm, while a copy claiming the wrong fact,
dropping its only successor, or returning where the original does not
must be rejected. Each rejection is paired with the untampered split,
and the helper predicates `refuted`/`kept`/`stands` are pinned
directly, so relaxing any of them breaks this file. -/

open Solver.Resource

-- The original graph: block 0 forks on value 0 into blocks 1 and 2;
-- each of those forks on value 0 into blocks 3 and 4, which return.
private def origG : Correlated.GFn := [
  ⟨[], [], [(1, some (0, true)), (2, some (0, false))], false⟩,
  ⟨[], [], [(3, some (0, true)), (4, some (0, false))], false⟩,
  ⟨[], [], [(3, some (0, true)), (4, some (0, false))], false⟩,
  ⟨[], [], [], true⟩,
  ⟨[], [], [], true⟩]

-- The split graph: block 1 is entered with value 0 true, so only its
-- true arm (block 3) is kept; block 2 is entered with value 0 false,
-- so only its false arm (block 4) is kept. Both refuted arms have no
-- successor in the split graph.
private def refutedFn : Fn := ⟨⟨0, 0, [0], []⟩, [
  ⟨[], [1, 2], false, [0], [], []⟩,
  ⟨[], [3], false, [0], [], []⟩,
  ⟨[], [4], false, [0], [], []⟩,
  ⟨[], [], true, [0], [], []⟩,
  ⟨[], [], true, [0], [], []⟩]⟩

private def refutedOrigin : List (Nat × Correlated.Facts) :=
  [(0, []), (1, [(0, true)]), (2, [(0, false)]), (3, []), (4, [])]

-- The untampered split is accepted: each kept arm stands, and each
-- refuted arm is dropped without a successor.
example : Correlated.checkSplits (.leaf 0 refutedFn)
    [⟨0, origG, refutedOrigin⟩] = true := by decide

-- Block 1 claiming the false fact instead of the true one refutes the
-- wrong arm: the false arm still needs a successor standing for
-- block 4, but block 1's only successor is block 3.
example : Correlated.checkSplits (.leaf 0 refutedFn)
    [⟨0, origG, refutedOrigin.set 1 (1, [(0, false)])⟩] = false := by decide
-- Block 1 pointing at block 4 instead of block 3 leaves the true arm
-- with no successor standing for block 3.
example : Correlated.checkSplits (.leaf 0 ⟨⟨0, 0, [0], []⟩, [
    ⟨[], [1, 2], false, [0], [], []⟩,
    ⟨[], [4], false, [0], [], []⟩,
    ⟨[], [4], false, [0], [], []⟩,
    ⟨[], [], true, [0], [], []⟩,
    ⟨[], [], true, [0], [], []⟩]⟩)
    [⟨0, origG, refutedOrigin⟩] = false := by decide
-- Block 2 dropping its only successor leaves the unrefuted false arm
-- with nothing standing for block 4.
example : Correlated.checkSplits (.leaf 0 ⟨⟨0, 0, [0], []⟩, [
    ⟨[], [1, 2], false, [0], [], []⟩,
    ⟨[], [3], false, [0], [], []⟩,
    ⟨[], [], false, [0], [], []⟩,
    ⟨[], [], true, [0], [], []⟩,
    ⟨[], [], true, [0], [], []⟩]⟩)
    [⟨0, origG, refutedOrigin⟩] = false := by decide
-- Block 1 claiming no fact at all refutes neither arm, so both
-- successors are required and the single successor rejects.
example : Correlated.checkSplits (.leaf 0 refutedFn)
    [⟨0, origG, refutedOrigin.set 1 (1, [])⟩] = false := by decide
-- A non-returning copy of a returning original block is not a stand:
-- block 3 must return wherever origG's block 3 does, so dropping its
-- return rejects even though every arm is refuted away.
example : Correlated.checkSplits (.leaf 0 ⟨⟨0, 0, [0], []⟩, [
    ⟨[], [1, 2], false, [0], [], []⟩,
    ⟨[], [3], false, [0], [], []⟩,
    ⟨[], [4], false, [0], [], []⟩,
    ⟨[], [], false, [0], [], []⟩,
    ⟨[], [], true, [0], [], []⟩]⟩)
    [⟨0, origG, refutedOrigin⟩] = false := by decide

-- The helper predicates, pinned directly: `refuted` drops an arm only
-- when the kept facts contain the opposite outcome.
example : Correlated.refuted [(0, true)] (some (0, false)) = true := by decide
example : Correlated.refuted [(0, true)] (some (0, true)) = false := by decide
example : Correlated.refuted [] (some (0, true)) = false := by decide
example : Correlated.refuted [(0, true)] none = false := by decide
example : Correlated.refuted [(0, true), (1, false)] (some (1, true)) = true := by decide
-- `kept` forgets exactly the values the block defines.
example : Correlated.kept [0] [(0, true), (1, false)] = [(1, false)] := by decide
example : Correlated.kept [] [(0, true)] = [(0, true)] := by decide
example : Correlated.kept [0, 1] [(0, true), (1, false), (2, true)] = [(2, true)] := by decide
-- `stands` requires the same actions, the same original block, and
-- entry facts contained in what the predecessor established.
example : Correlated.stands refutedFn ⟨0, origG, refutedOrigin⟩ 3 []
    ⟨[], [], [], true⟩ 3 = true := by decide
example : Correlated.stands refutedFn ⟨0, origG, refutedOrigin⟩ 4 []
    ⟨[], [], [], true⟩ 3 = false := by decide
example : Correlated.stands refutedFn ⟨0, origG, refutedOrigin⟩ 3 []
    ⟨[.acq 1], [], [], true⟩ 3 = false := by decide
example : Correlated.stands refutedFn ⟨0, origG, refutedOrigin⟩ 1 [(0, true)]
    ⟨[], [], [(3, some (0, true)), (4, some (0, false))], false⟩ 1 = true := by decide
example : Correlated.stands refutedFn ⟨0, origG, refutedOrigin⟩ 1 []
    ⟨[], [], [(3, some (0, true)), (4, some (0, false))], false⟩ 1 = false := by decide
