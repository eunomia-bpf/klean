import Solver.Llvm.Semantics

/-! Negative soundness tests for scalar intrinsic calls the other suites do
not pin: the funnel-shift count is reduced modulo the width rather than
poisoning like a plain shift, reversal and count intrinsics mask the
operand to the overload width before they read it, signed saturating
arithmetic clamps at the signed boundary (not the unsigned one), and
signed extrema order by signed value (not by host word). Each rejection
or surprise is paired with the untampered call at the same width, so a
change that reads the count or operand at a guessed width breaks this
file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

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
