import Solver.Llvm.Semantics

/-! Negative soundness tests for scalar-intrinsic tampering the other
negative suites do not pin together: saturation and extrema read their
signedness from the intrinsic name, so the same raw operands clamp (or
pick) differently under `s*` and `u*`; `llvm.abs` rejects the signed
minimum only under the `is_int_min_undef` flag and only for flag `≤ 1`;
count intrinsics return the width on a zero operand only under flag `0`;
funnel shifts reduce the count modulo the width instead of rejecting;
and a poison operand defers to poison while a wrong arity rejects. Each
verdict is paired with the untampered case, so a signedness swap, a
missing flag test, or a rejected count breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- Saturation clamps by the name's signedness: `200 + 200` overflows
-- unsigned and clamps to 255, but as signed `-56 + -56` it is -112.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.uadd.sat.i8",
    [(.int 8 200), (.int 8 200)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 255) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.sadd.sat.i8",
    [(.int 8 200), (.int 8 200)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 144) | none => false)
-- `100 + 100` clamps only in the signed form; the unsigned form keeps 200.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.sadd.sat.i8",
    [(.int 8 100), (.int 8 100)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 127) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.uadd.sat.i8",
    [(.int 8 100), (.int 8 100)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 200) | none => false)
-- `128 - 1` underflows only signed: `-128 - 1` clamps back to 128,
-- while the unsigned form is 127.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.ssub.sat.i8",
    [(.int 8 128), (.int 8 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 128) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.usub.sat.i8",
    [(.int 8 128), (.int 8 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 127) | none => false)
-- `127 - 255` is `127 - (-1)` signed, clamping to 127; unsigned it
-- underflows to 0.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.ssub.sat.i8",
    [(.int 8 127), (.int 8 255)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 127) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.usub.sat.i8",
    [(.int 8 127), (.int 8 255)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 0) | none => false)

-- Extrema complete the `s*`/`u*` square: `200` is `-56` signed, so
-- `smax` picks `100` while `umax` picks `200`.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.umax.i8",
    [(.int 8 200), (.int 8 100)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 200) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.smax.i8",
    [(.int 8 200), (.int 8 100)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 100) | none => false)

-- A poison operand defers to poison in a saturating or extremum call,
-- in either argument position, instead of clamping a word.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.uadd.sat.i8",
    [.poison, (.int 8 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.smax.i8",
    [(.int 8 1), .poison], some (.i 8), false⟩) with
  | some st => st.get "v" == some .poison | none => false)
-- A wrong arity rejects outright, for saturation and extrema alike.
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.uadd.sat.i8",
  [(.int 8 1)], some (.i 8), false⟩)).isNone
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.smax.i8",
  [(.int 8 1), (.int 8 2), (.int 8 3)], some (.i 8), false⟩)).isNone

-- `llvm.abs` takes the absolute value of a negative word under either
-- flag, and the signed minimum only when the flag is `0`.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.abs.i8",
    [(.int 8 200), (.int 1 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 56) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.abs.i8",
    [(.int 8 7), (.int 1 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 7) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.abs.i8",
    [.poison, (.int 1 0)], some (.i 8), false⟩) with
  | some st => st.get "v" == some .poison | none => false)
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.abs.i8",
  [(.int 8 1)], some (.i 8), false⟩)).isNone

-- A zero operand counts as the full width only under flag `0`; the
-- leading-zero form mirrors the pinned trailing form.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.ctlz.i8",
    [(.int 8 0), (.int 1 0)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 8) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.ctlz.i8",
    [(.int 8 0), (.int 1 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some .poison | none => false)
-- The untampered counts read the operand: `128` has no leading zero
-- and `1` has seven.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.ctlz.i8",
    [(.int 8 128), (.int 1 0)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.ctlz.i8",
    [(.int 8 1), (.int 1 0)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 7) | none => false)

-- A funnel count is reduced modulo the width: count `9` behaves as
-- count `1`, and count `16` as count `0`, rather than rejecting.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.fshl.i8",
    [(.int 8 1), (.int 8 128), (.int 8 9)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 3) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.fshl.i8",
    [(.int 8 1), (.int 8 128), (.int 8 16)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.fshl.i8",
    [(.int 8 1), (.int 8 128), (.int 8 0)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 1) | none => false)
-- A poison funnel operand defers to poison in either direction.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.fshr.i8",
    [.poison, (.int 8 128), (.int 8 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some .poison | none => false)

private def val (n : String) (args : List Val) (ty : Ty) : Option Rt :=
  applyInstr empty (some "v") (.call ⟨.fn n, args, some ty, false⟩)

-- A funnel count of the width itself is 0 modulo the width, not poison:
-- `fshl 1 2 8` is the identity rotation, while a plain `shl` by 8 poisons.
#guard (match val "llvm.fshl.i8" [(.int 8 1), (.int 8 2), (.int 8 8)] (.i 8) with
  | some st => st.get "v" == some (.word 1) | none => false)
-- A count above the width wraps: 9 mod 8 is 1.
#guard (match val "llvm.fshl.i8" [(.int 8 1), (.int 8 2), (.int 8 9)] (.i 8) with
  | some st => st.get "v" == some (.word 2) | none => false)
-- `fshr` with the same wrapped count takes from the low half.
#guard (match val "llvm.fshr.i8" [(.int 8 1), (.int 8 2), (.int 8 9)] (.i 8) with
  | some st => st.get "v" == some (.word 129) | none => false)
-- The count is read at the overload width: a host word of 2^8 + 1 masks
-- to 1 before the modulo, so it rotates by 1.
#guard (match val "llvm.fshl.i8" [(.int 8 1), (.int 8 2), (.int 32 (2 ^ 8 + 1))] (.i 8) with
  | some st => st.get "v" == some (.word 2) | none => false)
-- A funnel call whose count is unbound rejects, not default 0.
#guard (val "llvm.fshl.i8" [(.int 8 1), (.int 8 2), (.reg "missing")] (.i 8)).isNone
-- The plain shift by the width is still poison, so the funnel case
-- above is the funnel modulo, not a shared shift relaxation.
#guard (match applyInstr empty (some "v") (.binop .shl {} 8 (.int 8 1) (.int 8 8)) with
  | some st => st.get "v" == some .poison | none => false)

-- Reversals mask to the overload width first: `256` at width 8 is 0, so
-- `bitreverse` is 0 rather than a carry into the high bit, and `bswap`
-- of a 32-bit value above the overload width reads only the low bits.
#guard (match val "llvm.bitreverse.i8" [(.int 32 256)] (.i 8) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match val "llvm.bitreverse.i8" [(.int 32 129)] (.i 8) with
  | some st => st.get "v" == some (.word 129) | none => false)
#guard (match val "llvm.bswap.i16" [(.int 32 (2 ^ 16 + 0x1234))] (.i 16) with
  | some st => st.get "v" == some (.word 0x3412) | none => false)
-- `bswap` at a width that is not a multiple of 16 never parses, so the
-- same 16-bit value under the `i24` name is rejected, not evaluated.
#guard (val "llvm.bswap.i24" [(.int 24 0x123456)] (.i 24)).isNone
#guard (match val "llvm.bswap.i16" [(.int 16 0x1234)] (.i 16) with
  | some st => st.get "v" == some (.word 0x3412) | none => false)

-- Count intrinsics mask to the overload width: `ctpop` of 2^8 + 1 at
-- width 8 counts the low bit only, and `ctlz` of the same value reads 7.
#guard (match val "llvm.ctpop.i8" [(.int 32 (2 ^ 8 + 1))] (.i 8) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match val "llvm.ctlz.i8" [(.int 32 (2 ^ 8 + 1)), (.int 1 0)] (.i 8) with
  | some st => st.get "v" == some (.word 7) | none => false)
#guard (match val "llvm.ctlz.i8" [(.int 32 (2 ^ 8 + 1)), (.int 1 1)] (.i 8) with
  | some st => st.get "v" == some (.word 7) | none => false)
-- A count flag above 1 rejects even when the value is nonzero, while
-- the same flag on a zero value with `is_zero_undef` is poison, not a
-- rejection: the flag test comes before the zero test.
#guard (val "llvm.ctlz.i8" [(.int 8 1), (.int 1 2)] (.i 8)).isNone
#guard (match val "llvm.ctlz.i8" [(.int 8 0), (.int 1 1)] (.i 8) with
  | some st => st.get "v" == some .poison | none => false)

-- Signed saturating arithmetic clamps at the signed boundary: 127 + 1
-- is 127, not 128 (the unsigned clamp) and not poison; -128 - 1 is
-- -128 (255 at width 8), not the unsigned 254.
#guard (match val "llvm.sadd.sat.i8" [(.int 8 127), (.int 8 1)] (.i 8) with
  | some st => st.get "v" == some (.word 127) | none => false)
#guard (match val "llvm.ssub.sat.i8" [(.int 8 128), (.int 8 1)] (.i 8) with
  | some st => st.get "v" == some (.word 128) | none => false)
-- In-range signed saturation is exact: -1 + 1 is 0.
#guard (match val "llvm.sadd.sat.i8" [(.int 8 255), (.int 8 1)] (.i 8) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- A poison operand defers to poison rather than clamping a guess.
#guard (match val "llvm.sadd.sat.i8" [.poison, (.int 8 1)] (.i 8) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match val "llvm.ssub.sat.i8" [(.int 8 1), .poison] (.i 8) with
  | some st => st.get "v" == some .poison | none => false)

-- Signed extrema order by signed value: 255 is -1 at width 8, so
-- `smin 255 1` is 255 (the signed smaller), not 1; the unsigned form
-- of the same operands is 1.
#guard (match val "llvm.smin.i8" [(.int 8 255), (.int 8 1)] (.i 8) with
  | some st => st.get "v" == some (.word 255) | none => false)
#guard (match val "llvm.smax.i8" [(.int 8 255), (.int 8 1)] (.i 8) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match val "llvm.umin.i8" [(.int 8 255), (.int 8 1)] (.i 8) with
  | some st => st.get "v" == some (.word 1) | none => false)
-- Extremum operands above the overload width mask first: 2^8 + 255 is
-- -1 at width 8, so `smin` still picks it over 1.
#guard (match val "llvm.smin.i8" [(.int 32 (2 ^ 8 + 255)), (.int 8 1)] (.i 8) with
  | some st => st.get "v" == some (.word 255) | none => false)
#guard (val "llvm.smin.i8" [(.int 8 1)] (.i 8)).isNone
#guard (val "llvm.smin.i8" [(.int 8 1), (.int 8 2), (.int 8 3)] (.i 8)).isNone

-- `abs` reads the flag at width 1 and masks the value: 256 is 0 at
-- width 8, not the signed minimum, so the `is_int_min_undef` flag does
-- not poison it; 128 is the minimum, so the flag poisons it.
#guard (match val "llvm.abs.i8" [(.int 32 256), (.int 1 1)] (.i 8) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match val "llvm.abs.i8" [(.int 8 128), (.int 1 1)] (.i 8) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match val "llvm.abs.i8" [(.int 8 255), (.int 1 1)] (.i 8) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (val "llvm.abs.i8" [(.int 8 1), (.int 1 2)] (.i 8)).isNone
