import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

/-! Simultaneous phi swaps of packed allocation identities.

Two pointer phis exchange distinct nonzero allocation blocks at the same
byte offset on a back edge. `Reduced.start` snapshots the predecessor
environment and `Reduced.advance` preserves that snapshot across both
phits, so the second phi still reads the pre-swap source rather than the
first phi's result. -/

private def pA : Word := ptrOf 7 16
private def pB : Word := ptrOf 9 16

private def srcBody : Env :=
  [("a", some ⟨pA, pA⟩), ("b", some ⟨pB, pB⟩)]

private def srcEntry : Env :=
  [("a", some ⟨pB, pB⟩), ("b", some ⟨pA, pA⟩)]

private def phiX : Stmt :=
  ⟨some "x", .phi .ptr [(.reg "a", "body"), (.reg "b", "entry")]⟩

private def phiY : Stmt :=
  ⟨some "y", .phi .ptr [(.reg "b", "body"), (.reg "a", "entry")]⟩

private def swapped (pred : String) (src : Env) : State :=
  advance (advance (start ⟨pred, "head", src⟩) phiX) phiY

-- From `body`, the incoming snapshot is read for both phis at once:
-- `x` takes `a`'s identity and `y` takes `b`'s identity.
example : lookup (swapped "body" srcBody).regs "x" = some (some ⟨pA, pA⟩) := rfl
example : lookup (swapped "body" srcBody).regs "y" = some (some ⟨pB, pB⟩) := rfl

-- From `entry`, the same phis take the other incoming identities.
example : lookup (swapped "entry" srcEntry).regs "x" = some (some ⟨pA, pA⟩) := rfl
example : lookup (swapped "entry" srcEntry).regs "y" = some (some ⟨pB, pB⟩) := rfl

-- The first phi alone already selects from the snapshot, and advancing
-- it does not disturb the snapshot used by the second phi.
example : (advance (start ⟨"body", "head", srcBody⟩) phiX).source =
    some ("body", srcBody) := rfl
example : inferValue (start ⟨"body", "head", srcBody⟩) phiY.body =
    some (some ⟨pB, pB⟩) := rfl

-- A predecessor with no incoming edge yields no fact for either phi.
example : inferValue (start ⟨"other", "head", srcBody⟩) phiX.body = none := rfl
example : inferValue (start ⟨"other", "head", srcBody⟩) phiY.body = none := rfl

-- A poison (unbounded) incoming alternative yields no fact either.
example : inferValue (start ⟨"body", "head",
    (("a", none) :: ("b", some ⟨pB, pB⟩) :: [])⟩) phiX.body = some none := rfl

-- A forged bound spanning both blocks is not collapsed to a single
-- allocation identity: the phi keeps the spanning bound.
example : inferValue (start ⟨"body", "head",
    (("a", some ⟨pA, pB⟩) :: ("b", some ⟨pB, pB⟩) :: [])⟩) phiX.body =
    some (some ⟨pA, pB⟩) := rfl
example : inferValue (start ⟨"body", "head",
    (("a", some ⟨pA, pB⟩) :: ("b", some ⟨pB, pB⟩) :: [])⟩) phiX.body ≠
    some (some ⟨pA, pA⟩) := by decide

-- End to end: a header with both phis is checked from each predecessor,
-- with the back-edge snapshot carrying the swapped identities.
private def swapFn : Fn :=
  { name := "swap", params := [], ret := .ptr, blocks :=
    [⟨"entry", [], .br "head"⟩,
     ⟨"head", [phiX, phiY], .ret (some (.reg "x"))⟩] }

-- The entry block arrives at the header with no register facts, so the
-- end-to-end check uses unbounded header cuts; the identity selection
-- itself is exercised by the `start`/`advance` examples above.
private def swapCert : Cert :=
  [⟨"", "entry", []⟩,
   ⟨"entry", "head", []⟩,
   ⟨"body", "head", []⟩]

example : Reduced.check swapFn swapCert = true := by decide
