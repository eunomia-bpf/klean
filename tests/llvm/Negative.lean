import Solver.Llvm.Semantics

/-! Negative soundness tests for the executable semantics: tampered operands,
flagged arithmetic, uninitialised loads, call oracles, phi predecessors, loop
bounds and returns must be rejected (`none` / `poison`), never accepted as a
well-defined value. Each rejection is a kernel computation, so a semantics
change that quietly accepts the tampered case breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A `nuw` addition whose result wraps is rejected, not wrapped.
example : evalBinary .add { nuw := true } 8 (.word 255) (.word 1) = some .poison := by decide
example : evalBinary .add {} 8 (.word 255) (.word 1) = some (.word 0) := by decide
/-- A `nsw` addition that overflows signed range is rejected. -/
example : evalBinary .add { nsw := true } 8 (.word 127) (.word 1) = some .poison := by decide
/-- A `nuw` subtraction underflowing zero is rejected. -/
example : evalBinary .sub { nuw := true } 8 (.word 0) (.word 1) = some .poison := by decide
/-- An `exact` shift with a non-zero discarded part is deferred to poison. -/
example : evalBinary .lshr { exact := true } 8 (.word 3) (.word 1) = some .poison := by decide
/-- A division by zero is immediate UB: `none`, not poison. -/
example : evalBinary .udiv {} 8 (.word 5) (.word 0) = none := by decide
example : evalBinary .sdiv {} 8 (.word 5) (.word 0) = none := by decide
/-- `sdiv` of the signed minimum by `-1` is immediate UB, not a wrapped value. -/
example : evalBinary .sdiv {} 8 (.word 128) (.word 255) = none := by decide
/-- An out-of-range shift amount defers to poison. -/
example : evalBinary .shl {} 8 (.word 1) (.word 8) = some .poison := by decide
/-- `nuw` multiplication overflowing the width is rejected. -/
example : evalBinary .mul { nuw := true } 8 (.word 16) (.word 16) = some .poison := by decide
/-- A `disjoint` or with overlapping operands is rejected. -/
example : evalBinary .or { disjoint := true } 8 (.word 3) (.word 1) = some .poison := by decide
/-- `exact` division with a remainder is rejected. -/
example : evalBinary .udiv { exact := true } 8 (.word 7) (.word 2) = some .poison := by decide

/-- A poison dividend over minus one is UB even though the dividend may not be
the signed minimum; the flag-free result would otherwise look defined. -/
example : evalBinary .sdiv {} 32 .poison (.word (2 ^ 32 - 1)) = none := by decide
/-- A poisoned divisor is UB, not poison. -/
example : evalBinary .udiv {} 32 (.word 4) .poison = none := by decide
/-- A poisoned operand of plain arithmetic defers to poison. -/
example : evalBinary .add {} 32 .poison (.word 4) = some .poison := by decide

-- A flagged `add` through `applyInstr` binds poison, not the wrapped word.
#guard (match applyInstr empty (some "r") (.binop .add { nuw := true } 8 (.int 8 255) (.int 8 1)) with
  | some st => st.get "r" == some .poison | none => false)
-- The same addition without the flag binds the wrapped word.
#guard (match applyInstr empty (some "r") (.binop .add {} 8 (.int 8 255) (.int 8 1)) with
  | some st => st.get "r" == some (.word 0) | none => false)
-- Division by a zero constant is rejected by `applyInstr` as well.
#guard (applyInstr empty (some "r") (.binop .udiv {} 8 (.int 8 5) (.int 8 0))).isNone
-- Reading an unbound register is rejected.
#guard (applyInstr empty (some "r") (.binop .add {} 8 (.reg "missing") (.int 8 1))).isNone
-- A `nneg` zero-extension of a value with the sign bit set is poison.
#guard (match applyInstr empty (some "r") (.zext 8 32 (.int 8 128) true) with
  | some st => st.get "r" == some .poison | none => false)
-- A `nuw` truncation that drops a set bit is poison.
#guard (match applyInstr empty (some "r") (.trunc 32 8 (.int 32 256) { nuw := true }) with
  | some st => st.get "r" == some .poison | none => false)

-- A load from a fresh allocation reads uninitialised bytes: rejected.
#guard (applyInstr { mem := (Mem.empty.alloc 4).1 } (some "r") (.load (.i 32) (.int 64 0) 4)).isNone
-- A store to an out-of-bounds offset is rejected, not silently dropped.
#guard (applyInstr { mem := (Mem.empty.alloc 4).1 } none (.store (.i 32) (.int 64 4) (.int 32 7) 4)).isNone

-- A call with no oracle entry is rejected instead of returning a default.
#guard (applyInstr empty (some "r") (.call ⟨.fn "external", [], some (.i 32), false⟩)).isNone
-- A call with a poisoned argument is rejected.
#guard (applyInstr (empty.set "x" .poison) (some "r")
  (.call ⟨.fn "external", [.reg "x"], some (.i 32), false⟩)).isNone
-- An indirect call has no oracle and is rejected.
#guard (applyInstr empty (some "r") (.call ⟨.indirect (.reg "fp"), [], some (.i 32), false⟩)).isNone

-- A phi with no incoming edge for the predecessor is rejected.
#guard (applyInstr { empty with pred := "nowhere" } (some "i")
  (.phi (.i 32) [(.int 32 0, "entry"), (.int 32 1, "body")])).isNone
-- The same phi with the right predecessor selects its incoming value.
#guard (match applyInstr { empty with pred := "body" } (some "i")
  (.phi (.i 32) [(.int 32 0, "entry"), (.int 32 1, "body")]) with
  | some st => st.get "i" == some (.word 1) && st.phiRegs == some [] | none => false)

-- An unmodelled `callbr` terminator produces no successor.
#guard (finish empty .void (.callbr ⟨.fn "x", [], none, false⟩ "t" ["f"])).isNone
-- `unreachable` produces no successor.
#guard (finish empty .void .unreachable).isNone
-- A poison branch condition is UB, not a default branch.
#guard (finish { empty with regs := [("c", .poison)] } .void (.cbr (.reg "c") "a" "b")).isNone
-- Returning a poison value yields a poison result, not a word.
#guard (match finish empty .void (.ret (some .poison)) with
  | some (.done .poison) => true | _ => false)
-- Returning an unbound register is rejected.
#guard (finish empty .void (.ret (some (.reg "missing")))).isNone

/-- The counting loop returns `n` for `n < 2^32` and rejects running out of
fuel: the loop bound is part of the verdict, not an assumption. -/
private def count : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }

example : runEntry count 10 [3] = some 3 := by decide
/-- Zero fuel rejects the loop instead of returning a partial count. -/
example : runEntry count 0 [3] = none := by decide
/-- Too little fuel for `n = 3` (four visits plus the return) rejects. -/
example : runEntry count 4 [3] = none := by decide
/-- A loop whose body decreases the counter never reaches the return within
fuel: the tampered step is rejected rather than accepted as termination. -/
private def decreasing : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "body" then
      ⟨"body", [⟨some "next", .binop .sub {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩ else b }
example : runEntry decreasing 3 [3] = none := by decide
/-- A return of the wrong constant does not produce the loop result. -/
private def wrongReturn : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "done" then
      ⟨"done", [], .ret (some (.int 32 99))⟩ else b }
example : runEntry wrongReturn 10 [3] = some 99 := by decide
