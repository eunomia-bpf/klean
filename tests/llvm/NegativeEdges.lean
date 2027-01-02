import Solver.Llvm.Semantics

/-! Negative soundness tests for edges of the executable semantics that the
main negative suite does not pin: exact division/remainder flags, poison
propagation through extensions, null-address memory access, array `gep`,
empty `phi` incoming lists, `select` with an unbound unchosen arm, scalar
intrinsic arity and flag guards, and a loop whose step skips the bound.
Each rejection is a kernel computation paired with the untampered case. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- `exact` divisions and shifts with a discarded part defer to poison; the
-- flag-free versions give the wrapped value.
example : evalBinary .udiv { exact := true } 8 (.word 7) (.word 2) = some .poison := by decide
example : evalBinary .sdiv { exact := true } 8 (.word 7) (.word 2) = some .poison := by decide
example : evalBinary .ashr { exact := true } 8 (.word 3) (.word 1) = some .poison := by decide
example : evalBinary .udiv {} 8 (.word 7) (.word 2) = some (.word 3) := by decide
example : evalBinary .ashr {} 8 (.word 3) (.word 1) = some (.word 1) := by decide

-- Poison defers to poison through sign and zero extensions, including the
-- `nneg` form, while a concrete word extends normally.
#guard (match applyInstr empty (some "v") (.sext 8 32 .poison) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.zext 8 32 .poison true) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.sext 8 32 (.int 8 255)) with
  | some st => st.get "v" == some (.word (2 ^ 32 - 1)) | none => false)
-- Truncation of an unbound register is rejected.
#guard (applyInstr empty (some "v") (.trunc 32 8 (.reg "missing") {})).isNone

-- The null address is not a readable or writable block.
#guard (applyInstr empty (some "v") (.load (.i 32) .null 4)).isNone
#guard (applyInstr empty none (.store (.i 32) .null (.int 32 1) 4)).isNone

-- An array `gep` past the last element of a null base is rejected; index 0
-- is the base itself.
#guard (applyInstr empty (some "q") (.gep (.arr 2 (.i 32)) .null [⟨.i 64, .int 64 1⟩])).isNone
#guard (match applyInstr empty (some "q") (.gep (.arr 2 (.i 32)) .null [⟨.i 64, .int 64 0⟩]) with
  | some st => st.get "q" == some (.word 0) | none => false)

-- A `phi` with no incoming edge has no value to select.
#guard (applyInstr empty (some "v") (.phi (.i 32) [])).isNone

-- A word `select` condition ignores an unbound unchosen arm, but an unbound
-- chosen arm is rejected.
#guard (match applyInstr empty (some "v") (.select (.int 1 1) (.i 32) (.int 32 7) (.reg "missing")) with
  | some st => st.get "v" == some (.word 7) | none => false)
#guard (applyInstr empty (some "v") (.select (.int 1 1) (.i 32) (.reg "missing") (.int 32 7))).isNone

-- Funnel shifts: three words give the rotated value, two words are an arity
-- rejection, and a poison operand defers to poison.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.fshl.i8",
    [(.int 8 1), (.int 8 2), (.int 8 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 2) | none => false)
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.fshl.i8",
  [(.int 8 1), (.int 8 2)], some (.i 8), false⟩)).isNone
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.fshl.i8",
    [.poison, (.int 8 2), (.int 8 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some .poison | none => false)

-- Byte reversal requires a width divisible by 16; the 32-bit form reverses.
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.bswap.i24",
  [(.int 24 1)], some (.i 24), false⟩)).isNone
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.bswap.i32",
    [(.int 32 16909060)], some (.i 32), false⟩) with
  | some st => st.get "v" == some (.word 67305985) | none => false)

-- Saturating subtraction clamps on both sides; a poison extremum defers.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.ssub.sat.i8",
    [(.int 8 0), (.int 8 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 255) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.usub.sat.i8",
    [(.int 8 0), (.int 8 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.umin.i8",
    [.poison, (.int 8 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.sadd.sat.i8",
    [(.int 8 127), (.int 8 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 127) | none => false)

-- Count intrinsics and `abs` reject a flag above 1; the overload width in
-- the intrinsic name, not the argument width, decides the evaluation.
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.ctlz.i8",
  [(.int 8 0), (.int 8 2)], some (.i 8), false⟩)).isNone
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.abs.i8",
  [(.int 8 1), (.int 8 2)], some (.i 8), false⟩)).isNone
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.ctpop.i16",
    [(.int 32 7)], some (.i 16), false⟩) with
  | some st => st.get "v" == some (.word 3) | none => false)

-- A checked multiplication that overflows still reports both projections.
#guard (match applyInstr empty (some "v") (.checked .mul true 8 (.int 8 16) (.int 8 16)) with
  | some st => st.pairs == [("v", (.word 0, .word 1))] | none => false)
-- An `icmp samesign` with an unbound operand is rejected.
#guard (applyInstr empty (some "v") (.icmpSameSign .ult 8 (.reg "missing") (.int 8 1))).isNone

-- A loop whose step is 2 overshoots the bound: for `n = 3` it returns 4,
-- not 3, so the tampered step is visible in the verdict.
private def stepTwo : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 2)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }
example : runEntry stepTwo 10 [3] = some 4 := by decide
example : runEntry stepTwo 10 [2] = some 2 := by decide
