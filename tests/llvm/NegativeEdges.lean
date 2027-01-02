import Solver.Llvm.Semantics

/-! Negative soundness tests for edges of the executable semantics that the
main negative suite does not pin: exact division/remainder flags, poison
propagation through extensions, null-address memory access, array `gep`,
empty `phi` incoming lists, `select` with an unbound unchosen arm, scalar
intrinsic arity and flag guards, and a loop whose step skips the bound.
Each rejection is a kernel computation paired with the untampered case. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- An exact signed division with a discarded part defers to poison; the
-- flag-free versions give the wrapped value.
example : evalBinary .sdiv { exact := true } 8 (.word 7) (.word 2) = some .poison := by decide
example : evalBinary .udiv {} 8 (.word 7) (.word 2) = some (.word 3) := by decide
example : evalBinary .ashr {} 8 (.word 3) (.word 1) = some (.word 1) := by decide

-- Poison defers to poison through zero extension with `nneg` set.
#guard (match applyInstr empty (some "v") (.zext 8 32 .poison true) with
  | some st => st.get "v" == some .poison | none => false)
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

-- A loop whose body divides by zero never returns: the poison/division-UB
-- step is rejected, so the tampered body cannot masquerade as a counter.
private def divByZero : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .udiv {} 32 (.reg "i") (.int 32 0)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }
example : runEntry divByZero 10 [3] = none := by decide
example : runEntry divByZero 10 [0] = some 0 := by decide

-- A loop body returning the counter unchanged never advances, so the run
-- exhausts its fuel instead of returning the bound.
private def stuck : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 0)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }
example : runEntry stuck 6 [3] = none := by decide
example : runEntry stuck 6 [0] = some 0 := by decide

-- An `undef` loop step takes the zero witness, so the counter never
-- advances and the loop is rejected by fuel, exactly like the stuck loop.
private def undefStep : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") .undef⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }
example : runEntry undefStep 6 [3] = none := by decide
example : runEntry undefStep 6 [0] = some 0 := by decide

-- A `undef` returned value takes the zero witness, not the bound.
private def undefReturn : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some .undef)⟩] }
example : runEntry undefReturn 10 [3] = some 0 := by decide
example : runEntry undefReturn 10 [0] = some 0 := by decide

-- A step of two overshoots a bound of 3 and returns 4, but the same body
-- with a bound of 2 is exact, so the overshoot is attributable to the step.
private def twoStep : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 2)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }
example : runEntry twoStep 10 [3] = some 4 := by decide
example : runEntry twoStep 10 [2] = some 2 := by decide

-- `finish` rejects a poison branch condition and a poison `switch` selector
-- (no successor), while an `undef` condition takes the false successor.
#guard (finish { empty with regs := [("c", .poison)] } .void (.cbr (.reg "c") "a" "b")).isNone
#guard (match finish { empty with regs := [("c", .word 0)] } .void (.cbr (.reg "c") "a" "b") with
  | some (.jump "b") => true | _ => false)
#guard (finish empty (.i 32) (.switch .poison "d" [⟨1, "one"⟩])).isNone
#guard (match finish empty (.i 32) (.switch .undef "d" [⟨1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)

-- A `checked` pair with a poison operand reports poison in both fields, and
-- an unbound operand rejects the whole instruction.
#guard (match applyInstr empty (some "p") (.checked .add true 8 .poison (.int 8 1)) with
  | some st => (match applyInstr st (some "a") (.extractvalue (.reg "p") 0) with
      | some st' => st'.get "a" == some .poison | none => false)
  | none => false)
#guard (match applyInstr empty (some "p") (.checked .add true 8 .poison (.int 8 1)) with
  | some st => (match applyInstr st (some "b") (.extractvalue (.reg "p") 1) with
      | some st' => st'.get "b" == some .poison | none => false)
  | none => false)
#guard (applyInstr empty (some "p") (.checked .add true 8 (.reg "missing") (.int 8 1))).isNone

-- A poison division by zero is immediate UB (`none`), not poison, and a
-- poisoned divisor of `urem`/`srem` is UB too.
example : evalBinary .udiv {} 32 .poison (.word 0) = none := by decide
example : evalBinary .sdiv {} 32 .poison (.word 0) = none := by decide
example : evalBinary .urem {} 32 (.word 4) .poison = none := by decide
example : evalBinary .srem {} 32 .poison (.word 3) = some .poison := by decide

-- A poisoned operand of a flagged `shl` defers to poison, and a `nsw` shift
-- whose result drops the sign bit is poison.
example : evalBinary .shl { nuw := true } 8 .poison (.word 1) = some .poison := by decide
example : evalBinary .shl { nsw := true } 8 (.word 64) (.word 1) = some .poison := by decide

-- A width-0 `binop` and `icmp` fall back to 32 bits rather than rejecting,
-- so a tampered width-0 instruction is still checked at the default width.
#guard (match applyInstr empty (some "r") (.binop .add {} 0 (.int 0 40) (.int 0 2)) with
  | some st => st.get "r" == some (.word 42) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ult 0 (.int 0 1) (.int 0 2)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (applyInstr empty (some "r") (.binop .add {} 0 (.reg "missing") (.int 0 2))).isNone

-- A `select` on an `undef` condition takes the else arm, and a `select` on
-- a poison condition binds poison even when both arms are defined.
#guard (match applyInstr empty (some "v") (.select .undef (.i 32) (.int 32 1) (.int 32 2)) with
  | some st => st.get "v" == some (.word 2) | none => false)
#guard (match applyInstr empty (some "v") (.select .poison (.i 32) (.int 32 1) (.int 32 2)) with
  | some st => st.get "v" == some .poison | none => false)

-- `va_end` is not a `va_list` writer, so it falls through to the void-call
-- path and leaves the register unchanged, unlike `va_start`/`va_copy`.
#guard (match applyInstr { empty with regs := [("x", .word 5)] } (some "v")
    (.call ⟨.fn "llvm.va_end.p0", [(.int 32 0)], none, false⟩) with
  | some st => st.get "x" == some (.word 5) | none => false)
