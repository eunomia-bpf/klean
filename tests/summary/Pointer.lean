import Solver.Llvm.ReducedProduct

/-! Check pointer identity at the instruction boundary for arbitrary replay
bindings. The extraction tests in check.py also execute the consuming branch. -/
open Klean.Llvm

private def result (r : Rt) (pred : IcmpPred) (a b : Val) : Option Scalar := do
  let t ← applyInstr r (some "c") (.icmp pred .ptr a b)
  t.get "c"

example (r : Rt) (p : Word) :
    result { r with args := [p] } .eq (.arg 0) .null =
      some (.word (if p = 0 then 1 else 0)) := by
  simp [result, applyInstr, evalScalar, comparePtr, Rt.bindResult, Rt.set, Rt.get]

example (r : Rt) (p q : Word) :
    result { r with args := [p, q] } .ne (.arg 0) (.arg 1) =
      some (.word (if p ≠ q then 1 else 0)) := by
  simp [result, applyInstr, evalScalar, comparePtr, Rt.bindResult, Rt.set, Rt.get]

example (r : Rt) (p q : Word) (diff : blockOf p ≠ blockOf q) :
    result { r with args := [p, q] } .ult (.arg 0) (.arg 1) =
      some (.word (if r.ptrOrder .ult p q then 1 else 0)) := by
  simp [result, applyInstr, evalScalar, comparePtr, diff, Rt.bindResult, Rt.set, Rt.get]

example (r : Rt) (pred : IcmpPred) :
    result r pred .poison .null = some .poison ∧
    result r pred .null .poison = some .poison := by
  simp [result, applyInstr, evalScalar, Rt.bindResult, Rt.set, Rt.get]

-- No literal integer bound follows from an order on abstract addresses.
example (a : Reduced.State) (flag n : String) (k : Int) :
    Reduced.testOf a ⟨some flag, .icmp .ult .ptr (.reg n) (.int 64 k)⟩ = none := rfl

example (name : String) : Reduced.read [] 64 (.glob name) = some none := rfl

-- Neither the selected value nor the join may discard the allocation.
example (p : Word) :
    Reduced.selectValue (some ⟨1, 1⟩) (Reduced.exactWord p) none = Reduced.exactWord p := rfl

example :
    Reduced.selectValue none (Reduced.exactWord (ptrOf 9 16)) (Reduced.exactWord (ptrOf 7 16)) =
      some (some ⟨ptrOf 7 16, ptrOf 9 16⟩) := by decide +kernel

example : Reduced.selectValue none (Reduced.exactWord 1) none = none := rfl

example (a : Reduced.State) :
    Reduced.inferValue a (.freeze .ptr .poison) = some none ∧
    Reduced.inferValue a (.freeze .ptr .undef) = some none := ⟨rfl, rfl⟩
