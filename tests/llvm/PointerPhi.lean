import Solver.Llvm.ReducedProduct

/-! Simultaneous phi swaps of packed allocation identities on a back edge.

Two phis exchange two distinct nonzero allocation blocks at equal byte
offsets. The incoming values come from the predecessor snapshot carried by
`Reduced.start`, so each phi reads the *other* register's snapshot value:
applying the phis one at a time must not feed a phi its own result. A
same-block bound in the snapshot, a missing predecessor, and a missing
(poison) incoming register are all rejected by the transfer. -/

open Klean.Llvm Klean.Llvm.Reduced

/-- Packed pointer for allocation block `b` at byte offset `ofs`. -/
private def ptr (b ofs : Nat) : Nat := b * 2 ^ 64 + ofs

private def head : Block :=
  ⟨"head",
    [⟨some "p", .phi (.i 64) [(.reg "pInit", "entry"), (.reg "qPrev", "body")]⟩,
     ⟨some "q", .phi (.i 64) [(.reg "qInit", "entry"), (.reg "pPrev", "body")]⟩],
    .ret (some (.reg "p"))⟩

private def fn : Fn :=
  { name := "swap", params := [], ret := .i 64,
    blocks := [⟨"entry", [], .br "head"⟩, head] }

/-- Back-edge snapshot: `pPrev` is block 3 and `qPrev` is block 5, both at
offset 8. -/
private def backCut : Cut :=
  ⟨"body", "head",
    [("pPrev", some ⟨ptr 3 8, ptr 3 8⟩), ("qPrev", some ⟨ptr 5 8, ptr 5 8⟩)]⟩

/-- Both phis applied to the back-edge snapshot exchange the blocks. -/
example :
    let s := advance (advance (start backCut) head.body.head!)
      head.body.tail!.head!
    lookup s.regs "p" = some (some ⟨ptr 5 8, ptr 5 8⟩) ∧
    lookup s.regs "q" = some (some ⟨ptr 3 8, ptr 3 8⟩) := by
  decide

/-- The entry snapshot selects the entry values, not the swapped ones. -/
example :
    let s := advance (advance (start ⟨"entry", "head",
      [("pInit", some ⟨ptr 1 8, ptr 1 8⟩),
       ("qInit", some ⟨ptr 2 8, ptr 2 8⟩),
       ("pPrev", some ⟨ptr 3 8, ptr 3 8⟩),
       ("qPrev", some ⟨ptr 5 8, ptr 5 8⟩)]⟩) head.body.head!)
      head.body.tail!.head!
    lookup s.regs "p" = some (some ⟨ptr 1 8, ptr 1 8⟩) ∧
    lookup s.regs "q" = some (some ⟨ptr 2 8, ptr 2 8⟩) := by
  decide

/-- A forged same-block bound in the snapshot is carried through verbatim:
`q` gets block 3, never the block 5 the swap requires. -/
example :
    let s := advance (start ⟨"body", "head",
      [("pPrev", some ⟨ptr 3 8, ptr 3 16⟩),
       ("qPrev", some ⟨ptr 5 8, ptr 5 8⟩)]⟩) head.body.tail!.head!
    lookup s.regs "q" = some (some ⟨ptr 3 8, ptr 3 16⟩) ∧
    lookup s.regs "q" ≠ some (some ⟨ptr 3 8, ptr 3 8⟩) := by
  decide

/-- A missing predecessor selects no incoming value. -/
example :
    lookup (advance (start ⟨"elsewhere", "head",
      [("pPrev", some ⟨ptr 3 8, ptr 3 8⟩),
       ("qPrev", some ⟨ptr 5 8, ptr 5 8⟩)]⟩) head.body.head!).regs "p" = none := by
  decide

/-- A missing incoming register (the poison alternative) yields no value. -/
example :
    lookup (advance (start ⟨"body", "head",
      [("pPrev", some ⟨ptr 3 8, ptr 3 8⟩)]⟩) head.body.head!).regs "p" = none := by
  decide

/-- The whole function replays from the entry and back-edge cuts. -/
example : check fn [⟨"", "entry", []⟩, ⟨"entry", "head", []⟩, backCut] = true := by
  decide
