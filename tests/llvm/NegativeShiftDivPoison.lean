import Solver.Llvm.Semantics

/-! Negative soundness tests for shift/division axes the main negative
suites do not pin: shift and divisor operands are masked to the
operation width *before* the amount/divisor test, a poison dividend or
divisor rejects (or defers to poison) according to the divisor, the
signed-minimum-by-minus-one quotient is rejected at the `evalBinary`
level, and `exact` on a quotient fires only on a nonzero residue. Each
rejection is paired with the untampered case just inside the boundary,
so a change that tests the raw operand, floors signed division, or
accepts the signed minimum breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- Shift amounts and divisors are masked to the width first: an
-- over-wide amount masking to an in-width value still computes, while
-- one masking to the width itself is immediate UB.
example : evalBinary .shl {} 8 (.word 1) (.word (2 ^ 8 + 7)) = some (.word 128) := by decide
example : evalBinary .shl {} 8 (.word 1) (.word (2 ^ 8 + 8)) = some .poison := by decide
example : evalBinary .lshr {} 8 (.word 255) (.word (2 ^ 8 + 7)) = some (.word 1) := by decide
-- `2 ^ 8` masks to amount 0, so the shift computes instead of rejecting.
example : evalBinary .shl {} 8 (.word 255) (.word (2 ^ 8)) = some (.word 255) := by decide
-- Over-wide values mask before the flag test as well: 256 masks to 0,
-- so the shift computes instead of rejecting on the raw operand.
example : evalBinary .shl {} 8 (.word 256) (.word 1) = some (.word 0) := by decide
example : evalBinary .shl {} 8 (.word 1) (.word 255) = some .poison := by decide

-- A poison divisor rejects the whole instruction; a poison dividend
-- defers to poison only when the divisor is usable.
example : evalBinary .udiv {} 8 (.word 5) .poison = none := by decide
example : evalBinary .udiv {} 8 .poison (.word 0) = none := by decide
example : evalBinary .udiv {} 8 .poison (.word 3) = some .poison := by decide
example : evalBinary .urem {} 8 .poison (.word 5) = some .poison := by decide
example : evalBinary .srem {} 8 .poison (.word 0) = none := by decide
-- A poison dividend with divisor minus one is immediate UB for signed
-- division: the dividend may stand for the signed minimum.
example : evalBinary .sdiv {} 8 .poison (.word 255) = none := by decide
example : evalBinary .sdiv {} 8 .poison (.word 3) = some .poison := by decide

-- The signed minimum divided or taken modulo minus one rejects at the
-- `evalBinary` level, while the value just above it divides normally.
example : evalBinary .sdiv {} 8 (.word 128) (.word 255) = none := by decide
example : evalBinary .srem {} 8 (.word 128) (.word 255) = none := by decide
example : evalBinary .sdiv {} 8 (.word 129) (.word 255) = some (.word 127) := by decide
-- Quotients truncate toward zero: 7 / -2 is -3, not -4.
example : evalBinary .sdiv {} 8 (.word 7) (.word 254) = some (.word 253) := by decide
example : evalBinary .srem {} 8 (.word 7) (.word 253) = some (.word 1) := by decide

-- `exact` on a quotient rejects only a nonzero residue; a remainder
-- operation keeps its residue regardless.
example : evalBinary .udiv { exact := true } 8 (.word 7) (.word 2) = some .poison := by decide
example : evalBinary .udiv { exact := true } 8 (.word 8) (.word 2) = some (.word 4) := by decide
example : evalBinary .urem {} 8 (.word 7) (.word 8) = some (.word 7) := by decide

-- `nsw`/`nuw` shifts reject at the signed/unsigned boundary itself,
-- and compute one step inside it.
example : evalBinary .shl { nsw := true } 8 (.word 128) (.word 1) = some .poison := by decide
example : evalBinary .shl { nuw := true } 8 (.word 127) (.word 1) = some (.word 254) := by decide

-- The same rejections through `applyInstr`: a poison divisor and a
-- poison dividend against a zero divisor reject the whole instruction,
-- while a usable divisor defers to poison.
#guard (applyInstr empty (some "v") (.binop .udiv {} 8 (.int 8 5) .poison)).isNone
#guard (applyInstr empty (some "v") (.binop .udiv {} 8 .poison (.int 8 0))).isNone
#guard (match applyInstr empty (some "v") (.binop .udiv {} 8 .poison (.int 8 3)) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.binop .shl { nsw := true } 8 (.int 8 128) (.int 8 1)) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.binop .shl { nsw := true } 8 (.int 8 32) (.int 8 1)) with
  | some st => st.get "v" == some (.word 64) | none => false)
