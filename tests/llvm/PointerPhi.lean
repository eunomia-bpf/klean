import Solver.Llvm.ReducedProduct

/-! Simultaneous pointer phi swaps in SSA replay. Two phis exchange distinct
nonzero allocation identities with equal byte offsets on a back edge; the
second phi must still read the predecessor snapshot, not the first phi's
result. A forged bound for the swapped result is rejected by `check`. -/
open Klean.Llvm

private def aPtr : Word := ptrOf 7 16
private def bPtr : Word := ptrOf 9 16

private def phiX : Instr :=
  .phi .ptr [(.reg "a", "entry"), (.reg "b", "body")]
private def phiY : Instr :=
  .phi .ptr [(.reg "b", "entry"), (.reg "a", "body")]

private def snapshot : Reduced.Env :=
  [("a", some ⟨aPtr, aPtr⟩), ("b", some ⟨bPtr, bPtr⟩)]

private def backEdge : Reduced.Cut :=
  ⟨"body", "head", snapshot⟩

-- Both phis read the same predecessor snapshot: x takes b, y takes a.
example :
    Reduced.lookup
      (Reduced.advance
        (Reduced.advance (Reduced.start backEdge) ⟨some "x", phiX⟩)
        ⟨some "y", phiY⟩).regs "x" = Reduced.exactWord bPtr := by
  decide

example :
    Reduced.lookup
      (Reduced.advance
        (Reduced.advance (Reduced.start backEdge) ⟨some "x", phiX⟩)
        ⟨some "y", phiY⟩).regs "y" = Reduced.exactWord aPtr := by
  decide

-- The snapshot is untouched by the first phi: x alone already takes b.
example :
    Reduced.lookup (Reduced.advance (Reduced.start backEdge) ⟨some "x", phiX⟩).regs "x"
      = Reduced.exactWord bPtr := by decide

-- A missing predecessor makes the phi undefined.
example :
    Reduced.lookup
      (Reduced.advance (Reduced.start ⟨"elsewhere", "head", snapshot⟩)
        ⟨some "x", phiX⟩).regs "x" = none := by decide

-- A poison incoming alternative makes the phi undefined.
example :
    Reduced.lookup
      (Reduced.advance (Reduced.start
        ⟨"body", "head", [("a", some ⟨aPtr, aPtr⟩), ("b", none)]⟩)
        ⟨some "x", .phi .ptr [(.reg "a", "entry"), (.poison, "body")]⟩).regs "x"
      = none := by decide

private def head : Block :=
  ⟨"head", [⟨some "x", phiX⟩, ⟨some "y", phiY⟩], .br "head"⟩

private def swapFn : Fn :=
  { name := "swap", params := [], ret := .ptr,
    blocks := [⟨"entry", [], .br "head"⟩, head] }

private def swappedEnv : Reduced.Env :=
  snapshot ++ [("x", some ⟨bPtr, bPtr⟩), ("y", some ⟨aPtr, aPtr⟩)]

-- Replaying the head block from the back-edge cut arrives with swapped bounds.
example :
    Reduced.replay { cuts := [⟨"head", "head", swappedEnv⟩] } "head" head.term
      (Reduced.start backEdge) none head.body = true := by
  decide

-- Forging the swapped bound (x keeps a's identity) is rejected by replay.
example :
    Reduced.replay { cuts := [⟨"head", "head",
      (snapshot ++ [("x", some ⟨aPtr, aPtr⟩), ("y", some ⟨bPtr, bPtr⟩)])⟩] } "head"
      head.term (Reduced.start backEdge) none head.body = false := by
  decide
