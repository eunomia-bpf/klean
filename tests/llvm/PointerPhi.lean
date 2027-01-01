import Solver.Llvm.ReducedProduct

/-! Simultaneous pointer phis on a back edge.

Two distinct nonzero allocation identities with equal byte offsets are
exchanged by two parallel phis. Both phis read the incoming predecessor
snapshot, so the second phi is not affected by the first phi's write.
The snapshot is dropped after the first non-phi statement, so a later
phi cannot re-read the predecessor.
-/
open Klean.Llvm Klean.Llvm.Reduced

/-- Allocation 1 at offset 16, and allocation 2 at the same offset. -/
private def allocA : Word := ptrOf 1 16
private def allocB : Word := ptrOf 2 16

/-- The predecessor snapshot: `a` holds allocation 1, `b` allocation 2. -/
private def predRegs : Env :=
  [("a", some ⟨allocA, allocA⟩), ("b", some ⟨allocB, allocB⟩)]

/-- Entry into the header from the predecessor `entry`. -/
private def entryCut : Cut := ⟨"entry", "head", predRegs⟩

/-- Exchange `a` and `b` through two parallel phis. -/
private def swap : List Stmt :=
  [⟨some "x", .phi .ptr [(.reg "b", "entry"), (.reg "a", "body")]⟩,
   ⟨some "y", .phi .ptr [(.reg "a", "entry"), (.reg "b", "body")]⟩]

/-- A non-phi statement following the phis drops the snapshot. -/
private def later : List Stmt := swap ++
  [⟨some "m", .icmp .ult 64 (.reg "a") (.int 64 0)⟩,
   ⟨some "z", .phi .ptr [(.reg "a", "entry"), (.reg "b", "entry")]⟩]

/-- Both phis read the snapshot: `x` gets allocation 2 and `y` allocation 1. -/
example : (swap.foldl advance (start entryCut)).regs =
    [("y", some ⟨allocA, allocA⟩), ("x", some ⟨allocB, allocB⟩)] ++ predRegs := rfl

/-- The source is still the entry snapshot after both phis. -/
example : (swap.foldl advance (start entryCut)).source = some ("entry", predRegs) := rfl

/-- A forged bound on allocation 1 does not satisfy allocation 2's exact word. -/
example : lookup predRegs "b" ≠ some (some ⟨allocA, allocA⟩) := by decide

/-- An absent predecessor selects no incoming value, so the phi is rejected. -/
example : (advance (start ⟨"other", "head", predRegs⟩)
    ⟨some "x", .phi .ptr [(.reg "b", "entry"), (.reg "a", "body")]⟩).regs =
  predRegs := rfl

/-- Once the source is dropped, a later phi cannot re-read the predecessor. -/
example : (later.foldl advance (start entryCut)).regs =
    [("m", some ⟨0, 1⟩), ("y", some ⟨allocA, allocA⟩),
     ("x", some ⟨allocB, allocB⟩)] ++ predRegs := rfl

/-- A poisoned incoming alternative yields no value for the phi. -/
example : (advance (start ⟨"entry", "head", [("a", some ⟨allocA, allocA⟩)]⟩)
    ⟨some "x", .phi .ptr [(.reg "b", "entry"), (.reg "a", "body")]⟩).regs =
  [("a", some ⟨allocA, allocA⟩)] := rfl
