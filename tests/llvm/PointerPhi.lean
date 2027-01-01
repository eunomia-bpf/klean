import Solver.Llvm.ReducedProduct

/-! Simultaneous phi swaps of packed allocation identities in SSA replay.
Two pointer phis on a back edge exchange distinct nonzero allocation
identities at equal byte offsets. Both phis must read the predecessor
snapshot taken by `Reduced.start`, not each other's fresh bindings. -/
open Klean.Llvm
open Reduced

/-- Predecessor bindings: `p` in allocation 7, `q` in allocation 9,
both at byte offset 16. -/
private def srcEnv : Env :=
  [("p", some ⟨ptrOf 7 16, ptrOf 7 16⟩), ("q", some ⟨ptrOf 9 16, ptrOf 9 16⟩)]

private def pPhi : Stmt :=
  ⟨some "p'", .phi .ptr [(.reg "q", "head"), (.reg "p", "entry")]⟩

private def qPhi : Stmt :=
  ⟨some "q'", .phi .ptr [(.reg "p", "head"), (.reg "q", "entry")]⟩

/-- On the back edge both phis read the snapshot: `p'` takes `q`'s
identity and `q'` takes `p`'s, preserving the incoming snapshot. -/
example :
    let s := advance (advance (start ⟨"head", "head", srcEnv⟩) pPhi) qPhi
    lookup s.regs "p'" = some (some ⟨ptrOf 9 16, ptrOf 9 16⟩) ∧
    lookup s.regs "q'" = some (some ⟨ptrOf 7 16, ptrOf 7 16⟩) ∧
    s.source = some ("head", srcEnv) := by decide +kernel

/-- On the entry edge each phi takes its own identity. -/
example :
    let s := advance (advance (start ⟨"entry", "head", srcEnv⟩) pPhi) qPhi
    lookup s.regs "p'" = some (some ⟨ptrOf 7 16, ptrOf 7 16⟩) ∧
    lookup s.regs "q'" = some (some ⟨ptrOf 9 16, ptrOf 9 16⟩) := by decide +kernel

/-- A forged same-block bound is not silently accepted as the other
identity: if the snapshot gives `q` the block of `p`, `p'` inherits
exactly that forged bound, and it is not allocation 9. -/
example :
    let forged : Env :=
      [("p", some ⟨ptrOf 7 16, ptrOf 7 16⟩), ("q", some ⟨ptrOf 7 16, ptrOf 7 16⟩)]
    lookup (advance (start ⟨"head", "head", forged⟩) pPhi).regs "p'" =
        some (some ⟨ptrOf 7 16, ptrOf 7 16⟩) ∧
    lookup (advance (start ⟨"head", "head", forged⟩) pPhi).regs "p'" ≠
        some (some ⟨ptrOf 9 16, ptrOf 9 16⟩) := by decide +kernel

/-- A missing predecessor selects no incoming value, so the phi
defines nothing rather than reusing a stale binding. -/
example :
    lookup (advance (start ⟨"other", "head", srcEnv⟩) pPhi).regs "p'" = none ∧
    lookup (advance (start ⟨"other", "head", srcEnv⟩) qPhi).regs "q'" = none := by
  decide +kernel

/-- A poison incoming alternative yields no bound. -/
example :
    inferValue (start ⟨"head", "head", srcEnv⟩)
        (.phi .ptr [(.poison, "head"), (.reg "p", "entry")]) = none := rfl

/-- The same swap verifies end to end through `Reduced.check`. -/
private def swapFn : Fn :=
  { name := "swap", params := [], ret := .void, blocks :=
    [⟨"entry", [⟨some "p", .alloca (.i 32) none⟩, ⟨some "q", .alloca (.i 32) none⟩],
      .br "head"⟩,
     ⟨"head", [pPhi, qPhi], .br "head"⟩] }

private def swapCuts : Cert :=
  [⟨"", "entry", []⟩,
   ⟨"entry", "head", [("p", none), ("q", none)]⟩,
   ⟨"head", "head", [("p", none), ("q", none)]⟩]

example : Reduced.check swapFn swapCuts = true := by decide
