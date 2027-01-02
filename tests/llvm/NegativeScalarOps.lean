import Solver.Llvm.Semantics

/-! Negative soundness tests for scalar LLVM intrinsics (`ctlz`/`cttz`/
`ctpop`, `bswap`/`bitreverse`, funnel shifts, min/max, saturating adds,
`llvm.abs`) the other negative suites do not pin at the checker: the
`is_nonzero` / `is_nonneg` flag is a bound, not a hint — a flag outside
`{0, 1}` or a poisoned zero under `is_nonzero` must not produce a word;
arity is exact at every position, so a surplus or missing operand is
rejected rather than truncated; `bswap` requires a byte-multiple width;
and a poison operand defers to poison instead of defaulting to zero.
Each rejection is paired with the untampered call. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- `ctlz`/`cttz` flag discipline: a flag above 1 is rejected, and
-- `is_nonzero = 1` on a zero operand is poison (the caller promised the
-- operand is nonzero), not the width.
example : BitCount.leading.eval 8 [.word 0, .word 1] = some .poison := by decide
example : BitCount.trailing.eval 8 [.word 0, .word 1] = some .poison := by decide
example : BitCount.leading.eval 8 [.word 0, .word 0] = some (.word 8) := by decide
example : BitCount.leading.eval 8 [.word 1, .word 1] = some (.word 7) := by decide
example : BitCount.leading.eval 8 [.word 0x80, .word 1] = some (.word 0) := by decide
example : BitCount.trailing.eval 8 [.word 4, .word 1] = some (.word 2) := by decide
example : BitCount.leading.eval 8 [.word 1, .word 2] = none := by decide
example : BitCount.trailing.eval 8 [.word 1, .word 255] = none := by decide
-- A flag read from an unbound register rejects through `applyInstr`.
#guard (applyInstr empty (some "r")
  (.call ⟨.fn "llvm.ctlz.i8", [.int 8 1, .reg "missing"], some (.i 8), false⟩)).isNone
#guard (match applyInstr empty (some "r")
    (.call ⟨.fn "llvm.cttz.i8", [.int 8 0, .int 8 1], some (.i 8), false⟩) with
  | some st => st.get "r" == some .poison | none => false)
#guard (match applyInstr empty (some "r")
    (.call ⟨.fn "llvm.cttz.i8", [.int 8 0, .int 8 0], some (.i 8), false⟩) with
  | some st => st.get "r" == some (.word 8) | none => false)

-- `ctpop` counts over exactly `w` bits: an operand past the width is
-- masked first, and a surplus operand rejects instead of being dropped.
example : BitCount.population.eval 8 [.word 0xFF] = some (.word 8) := by decide
example : BitCount.population.eval 8 [.word 0x1FF] = some (.word 8) := by decide
example : BitCount.population.eval 8 [.word 0x100] = some (.word 0) := by decide
example : BitCount.population.eval 8 [.word 0xFF, .word 0] = none := by decide
example : BitCount.population.eval 8 [] = none := by decide
example : BitCount.leading.eval 8 [.word 1] = none := by decide
example : BitCount.leading.eval 8 [.word 1, .word 0, .word 0] = none := by decide
#guard (intrinsic "llvm.ctpop.i8" [0xFF, 0] == none)
#guard (intrinsic "llvm.ctpop.i8" [] == none)
#guard (intrinsic "llvm.ctpop.i8" [0xFF] == some 8)

-- Poison defers through every count, reversal, and funnel shift.
example : BitCount.leading.eval 8 [.poison, .word 0] = some .poison := by decide
-- A poison flag does not match the word-flag pattern: the call rejects
-- outright rather than treating the flag as zero.
example : BitCount.trailing.eval 8 [.word 4, .poison] = none := by decide
example : BitCount.population.eval 8 [.poison] = some .poison := by decide
example : Reversal.eval .bytes 8 [.poison] = some .poison := by decide
example : (ScalarOp.funnelShift true).eval 8 [.poison, .word 0, .word 0] = some .poison := by decide
example : (ScalarOp.funnelShift false).eval 8 [.word 1, .word 0, .poison] = some .poison := by decide
#guard (match applyInstr empty (some "r")
    (.call ⟨.fn "llvm.bitreverse.i8", [.poison], some (.i 8), false⟩) with
  | some st => st.get "r" == some .poison | none => false)

-- `bswap` needs a whole number of bytes; `bitreverse` needs only a
-- positive width, and a vector type is never a scalar width.
#guard (Reversal.parse "llvm.bswap.i7").isNone
#guard (Reversal.parse "llvm.bswap.i8").isNone
#guard (Reversal.parse "llvm.bswap.i16").isSome
#guard (Reversal.parse "llvm.bitreverse.i7").isSome
#guard (Reversal.parse "llvm.bitreverse.v2i8").isNone
#guard (intrinsic "llvm.bswap.i8" [0xAB] == none)
#guard (intrinsic "llvm.bswap.i16" [0x1234] == some 0x3412)
#guard (intrinsic "llvm.bswap.i16" [0x1234, 0] == none)
#guard (intrinsic "llvm.bitreverse.i8" [0b10000001] == some 0b10000001)
#guard (intrinsic "llvm.bitreverse.i8" [0b00000110] == some 0b01100000)

-- Funnel shifts take exactly three words: a missing count rejects, a
-- surplus operand rejects, and a poisoned lane defers to poison.
#guard (intrinsic "llvm.fshl.i8" [1, 2] == none)
#guard (intrinsic "llvm.fshl.i8" [1, 2, 1, 0] == none)
#guard (intrinsic "llvm.fshr.i8" [0, 0b10000000, 1] == some 0b01000000)
example : (ScalarOp.funnelShift true).eval 8 [.word 1, .word 2] = none := by decide
example : (ScalarOp.funnelShift true).eval 8 [.word 1, .poison, .word 1] = some .poison := by decide

-- Saturating ops and min/max read their operands at the declared width:
-- an out-of-range argument wraps to the width first, and a surplus
-- operand rejects rather than being silently dropped.
#guard (intrinsic "llvm.uadd.sat.i8" [200, 100] == some 255)
#guard (intrinsic "llvm.uadd.sat.i8" [257, 256] == some 1)
#guard (intrinsic "llvm.uadd.sat.i8" [1, 2, 3] == none)
#guard (intrinsic "llvm.umin.i8" [256, 1] == some 0)
#guard (intrinsic "llvm.smax.i8" [255, 1] == some 1)
#guard (intrinsic "llvm.smax.i8" [255, 1, 0] == none)
example : (ScalarOp.limit true true).eval 8 [.word 255, .word 1] = some (.word 1) := by decide
example : (ScalarOp.limit false false).eval 8 [.word 0x100, .word 1] = some (.word 0) := by decide

-- `llvm.abs`: the `is_nonneg` flag is exact, a poisoned value defers
-- to poison, and the minimum signed value under `is_nonneg = 1` is
-- poison rather than a wrapped magnitude.
#guard (intrinsic "llvm.abs.i8" [0x80, 1] == none)
#guard (intrinsic "llvm.abs.i8" [0x80, 0] == some 128)
#guard (intrinsic "llvm.abs.i8" [0xFF, 0] == some 1)
#guard (intrinsic "llvm.abs.i8" [0xFF, 2] == none)
#guard (intrinsic "llvm.abs.i8" [5] == none)
example : ScalarOp.abs.eval 8 [.poison, .word 0] = some .poison := by decide
example : ScalarOp.abs.eval 8 [.word 0x80, .word 1] = some .poison := by decide
example : ScalarOp.abs.eval 8 [.word 0x80, .word 0] = some (.word 128) := by decide
example : ScalarOp.abs.eval 8 [.word 1, .word 2] = none := by decide

-- A full function: flipping the `is_nonzero` flag on a zero operand
-- poisons the count, so the return is rejected instead of answering
-- with the width.
private def countZero (flag : Val) : Fn :=
  { name := "countZero", params := [], ret := .i 8, blocks := [
      ⟨"entry", [⟨some "c", .call ⟨.fn "llvm.ctlz.i8", [.int 8 0, flag], some (.i 8), false⟩⟩],
        .ret (some (.reg "c"))⟩] }
example : runEntry (countZero (.int 8 0)) 10 [] = some 8 := by decide
example : runEntry (countZero (.int 8 1)) 10 [] = none := by decide
