import Solver.Flow.CallFrame

/-! Negative soundness tests for `Solver.EndToEnd.CallResource.check`, the
row-level call-graph resource checker consumed by `verified_correlated` /
`verified` under a `check t = true` hypothesis. `tests/calls/Resource.lean`
pins the happy paths and a few tamperings (forgotten holding, unreleased
return, wrong continuation order, hidden exit state, open effect), but not
the axes a certificate can lie on without touching those: the entry
invariant, the invariant a successor must carry after a block's effect,
successor and callee indices that fall outside the table or the CFG, a
callee whose `entry` does not match the caller's holdings, a `ban:`
guard against a kind the caller actually holds, and duplicate acquisitions
that a single `rel` must not discharge. Each rejection is a kernel
computation paired with the untampered row it was tampered from, so a
checker that rejected or accepted everything fails this file. These are
concrete fixed-graph replays of the checker, not unbounded proofs: they
pin the definitions the soundness theorems lift. -/

open Klean.Flow Solver.EndToEnd.CallResource

-- A leaf that acquires and releases its own guard and returns empty.
-- The block effect is `[] → ["guard"] → []`, so the entry invariant
-- and the sole exit state are both `[]`.
private def leaf : Row :=
  { cfg := ⟨1, 0, [], [(0, "acq:guard"), (0, "rel:guard"), (0, "ret")]⟩
    inv := #[some []], entry := [], exits := [[]], calls := [], openEffects := 0 }

example : check [leaf] = true := by decide +kernel

-- The entry invariant must be the row's declared `entry`: declaring
-- `["guard"]` while the certificate says the entry holds nothing (or
-- vice versa) breaks the entry obligation, and an entry block outside
-- the CFG has no invariant at all.
example : check [{ leaf with entry := ["guard"] }] = false := by decide +kernel
example : check [{ leaf with inv := #[some ["guard"]] }] = false := by decide +kernel
example : check [{ leaf with cfg := ⟨1, 1, [], [(0, "acq:guard"), (0, "rel:guard"),
    (0, "ret")]⟩ }] = false := by decide +kernel
-- An invariant array shorter than the CFG leaves block 0 unannotated
-- (vacuously accepted) only if the entry check still fires: entry is
-- `[]` but `invAt` is `none`, so the row is rejected.
example : check [{ leaf with inv := #[] }] = false := by decide +kernel

-- A `ban:guard` guard may only fire when `guard` is not held. The
-- untampered leaf never holds it, so it accepts; annotating the entry
-- as holding `guard` makes the guard fail even though the acquire /
-- release pair is otherwise balanced.
private def guardedLeaf : Row :=
  { cfg := ⟨1, 0, [], [(0, "ban:guard"), (0, "acq:guard"), (0, "rel:guard"),
      (0, "ret")]⟩
    inv := #[some []], entry := [], exits := [[]], calls := [], openEffects := 0 }

example : check [guardedLeaf] = true := by decide +kernel
example : check [{ guardedLeaf with inv := #[some ["guard"]] }] = false := by decide +kernel
example : check [{ guardedLeaf with entry := ["guard"] }] = false := by decide +kernel

-- Duplicate acquisitions stack: one `rel` discharges exactly one
-- occurrence. Acquiring `guard` twice and releasing it once leaves the
-- return holding `["guard"]`, so an exit claim of `[]` is rejected and
-- the honest exit claim accepts.
private def doubleAcq : Row :=
  { cfg := ⟨1, 0, [], [(0, "acq:guard"), (0, "acq:guard"), (0, "rel:guard"),
      (0, "ret")]⟩
    inv := #[some []], entry := [], exits := [[]], calls := [], openEffects := 0 }

example : check [doubleAcq] = false := by decide +kernel
example : check [{ doubleAcq with exits := [["guard"]] }] = true := by decide +kernel
-- Releasing twice against one acquire faults mid-block: the second
-- release has nothing held, so the block effect is `none`.
private def overRel : Row :=
  { cfg := ⟨1, 0, [], [(0, "acq:guard"), (0, "rel:guard"), (0, "rel:guard"),
      (0, "ret")]⟩
    inv := #[some []], entry := [], exits := [[]], calls := [], openEffects := 0 }

example : check [overRel] = false := by decide +kernel

-- A two-block row: block 0 acquires and branches to block 1, which
-- releases and returns. The successor invariant must be the effect of
-- block 0, so claiming `[]` at block 1 (or `["guard"]` after the
-- release) is rejected, as is an edge to a block outside the CFG.
private def twoBlock : Row :=
  { cfg := ⟨2, 0, [(0, 1)], [(0, "acq:guard"), (1, "rel:guard"), (1, "ret")]⟩
    inv := #[some [], some ["guard"]], entry := [], exits := [[]],
    calls := [], openEffects := 0 }

example : check [twoBlock] = true := by decide +kernel
example : check [{ twoBlock with inv := #[some [], some []] }] = false := by decide +kernel
example : check [{ twoBlock with inv := #[some [], some ["other"]] }] = false := by decide +kernel
example : check [{ twoBlock with cfg := ⟨2, 0, [(0, 2)],
    [(0, "acq:guard"), (1, "rel:guard"), (1, "ret")]⟩ }] = false := by decide +kernel
-- Unannotated blocks are vacuous in `checkBlock`, but the entry block
-- must still be annotated with `entry`: dropping block 1's annotation
-- alone accepts only if block 0's effect is not checked against it.
-- It is not, so the honest pair is pinned by the two cases above;
-- here the entry annotation is dropped, which the entry check rejects.
example : check [{ twoBlock with inv := #[none, some ["guard"]] }] = false := by decide +kernel

-- A caller that calls the leaf from its only block. The callee must
-- be entered with the caller's holdings at that block (`[]` here), and
-- the return block must expect the callee's exit state.
private def caller : Row :=
  { cfg := ⟨1, 0, [], [(0, "ret")]⟩
    inv := #[some []], entry := [], exits := [[]],
    calls := [(0, 1, [0])], openEffects := 0 }

example : check [caller, leaf] = true := by decide +kernel
-- A callee index outside the table cannot be entered.
example : check [{ caller with calls := [(0, 2, [0])] }, leaf] = false := by decide +kernel
-- The return block must be in the caller's CFG and must carry the
-- callee's exit state: naming a block past the end, or a block whose
-- invariant is not `[]`, is rejected. (The second case also breaks
-- the caller's own entry check, so the first is the sharp one.)
example : check [{ caller with calls := [(0, 1, [1])] }, leaf] = false := by decide +kernel
-- A callee whose declared `entry` does not match the caller's holdings
-- at the call site is rejected, even though the callee alone accepts
-- under its own entry: the caller holds nothing, the callee demands
-- `["guard"]`.
private def pickyLeaf : Row :=
  { cfg := ⟨1, 0, [], [(0, "ret")]⟩
    inv := #[some ["guard"]], entry := ["guard"], exits := [["guard"]],
    calls := [], openEffects := 0 }

example : check [pickyLeaf] = true := by decide +kernel
example : check [caller, pickyLeaf] = false := by decide +kernel
-- The callee's exit count must match the continuation count: a second
-- continuation for a callee with one exit, or none at all, is rejected.
example : check [{ caller with calls := [(0, 1, [0, 0])] }, leaf] = false := by decide +kernel
example : check [{ caller with calls := [(0, 1, [])] }, leaf] = false := by decide +kernel
-- A two-block caller that calls the leaf from block 1. After the
-- release block 1's holdings are `[]`, matching the callee's entry,
-- but the return block (block 1 itself) still carries the invariant
-- `["guard"]` from before the release, not the callee's exit `[]`:
-- the return-block invariant axis, isolated from the entry axis.
private def twoCaller : Row :=
  { cfg := ⟨2, 0, [(0, 1)], [(0, "acq:guard"), (1, "rel:guard"), (1, "ret")]⟩
    inv := #[some [], some ["guard"]], entry := [], exits := [[]],
    calls := [(1, 1, [1])], openEffects := 0 }

example : check [twoCaller, leaf] = false := by decide +kernel
-- Calling from block 0 instead fails on the other axis: block 0's
-- effect leaves `["guard"]` held, but the leaf is entered with `[]`.
example : check [{ twoCaller with calls := [(0, 1, [1])] }, leaf] = false := by decide +kernel
