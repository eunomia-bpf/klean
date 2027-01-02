import Solver.Llvm.Symbolic.Reader

open Klean.Llvm Klean.Llvm.Symbolic

/-! Negative soundness tests for `Reader.Fields.checkEntry`, the entry-state
gate that `ObjectFrame.checkWhole` (and therefore `closeWhole`) conjoins
with the path check. The path check alone cannot see a zero-byte cell, an
overlapping input/write pair, or a root the function never binds as a
pointer: each of those must be rejected here, while the untampered layout
against a pointer-rooted function is accepted. Concrete fixed-input
replays of the checker, not unbounded proofs: they pin the definition
that `Fields.entry` lifts from `checkEntry = true`. -/

namespace NegativeCheckEntry

private def root : Reader.Fields.Key := ("p", false)
private def src : Reader.Fields.Cell := ⟨⟨root, 2⟩, 16⟩
private def dst : Reader.Fields.Cell := ⟨⟨root, 4⟩, 16⟩
private def layout : Reader.Fields.Layout :=
  ⟨[root], [src], [dst], [src.toLocation, dst.toLocation]⟩

private def goodFn : Fn :=
  ⟨"read", [("p", .ptr)], .i 16, [⟨"entry", [], .ret (some (.int 16 0))⟩], false⟩

-- The untampered layout against a function binding `p` as a pointer is
-- accepted, so every rejection below is caused by the tamper alone.
example : Reader.Fields.checkEntry layout goodFn = true := by decide +kernel

-- A zero-bit cell has zero bytes: the `0 < c.bytes` conjunct rejects it
-- instead of letting a vacuous range stand in for a field.
example : Reader.Fields.checkEntry { layout with inputs := [⟨⟨root, 2⟩, 0⟩] }
    goodFn = false := by decide +kernel
example : Reader.Fields.checkEntry { layout with writes := [⟨⟨root, 4⟩, 0⟩] }
    goodFn = false := by decide +kernel

-- A write at offset `3` overlaps the input `[2, 4)`: the `apart`
-- conjunct rejects the shared byte instead of letting the seed
-- initialize it twice.
example : Reader.Fields.checkEntry { layout with writes := [⟨⟨root, 3⟩, 16⟩] }
    goodFn = false := by decide +kernel
-- Two inputs overlapping each other are rejected on the same conjunct.
example : Reader.Fields.checkEntry
    { layout with inputs := [src, ⟨⟨root, 3⟩, 16⟩] } goodFn = false := by
  decide +kernel

-- A cell rooted at a key the layout never declares maps outside the
-- root blocks, so the `fits` block bound rejects it.
example : Reader.Fields.checkEntry
    { layout with inputs := [⟨⟨("q", false), 2⟩, 16⟩] } goodFn = false := by
  decide +kernel

-- The root must be bound as a pointer parameter: a function with no
-- parameters, or one taking `p` as an integer, leaves the entry state
-- without the declared base pointer.
example : Reader.Fields.checkEntry layout
    { goodFn with params := [] } = false := by decide +kernel
example : Reader.Fields.checkEntry layout
    { goodFn with params := [("p", .i 64)] } = false := by decide +kernel

-- `Layout.valid` rejects the same overlaps and undeclared roots before
-- the path check ever runs: a write sharing a byte with an input, and a
-- write rooted outside `roots`.
example : Reader.Fields.Layout.valid
    { layout with writes := [⟨⟨root, 3⟩, 16⟩] } = false := by decide +kernel
example : Reader.Fields.Layout.valid
    { layout with writes := [⟨⟨("q", false), 4⟩, 16⟩] } = false := by
  decide +kernel
example : Reader.Fields.Layout.valid layout = true := by decide +kernel

end NegativeCheckEntry
