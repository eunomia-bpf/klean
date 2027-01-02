import Solver.Llvm.Semantics

/-! Negative soundness tests for `sext` and `trunc` semantics, and for the
`nneg` promise at widths other than 8, that the main negative suites do
not pin: `sext` must sign-extend from the source width (255 at `i8` is
-1, not 255), `trunc` must defer to poison when a set flag is violated
(`nuw` only when high bits are discarded, `nsw` only when the signed
reading changes), poison must stay poison through every cast, `undef`
must read as word 0, and an unbound operand must reject outright. Each
rejection is paired with the untampered cast at the same widths. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- `sext` sign-extends from the source width: the top source bit sets
-- every destination bit above it.
#guard (match applyInstr empty (some "v") (.sext 8 32 (.int 8 255)) with
  | some st => st.get "v" == some (.word (2 ^ 32 - 1)) | none => false)
#guard (match applyInstr empty (some "v") (.sext 8 32 (.int 8 128)) with
  | some st => st.get "v" == some (.word (2 ^ 32 - 128)) | none => false)
#guard (match applyInstr empty (some "v") (.sext 8 32 (.int 8 127)) with
  | some st => st.get "v" == some (.word 127) | none => false)
#guard (match applyInstr empty (some "v") (.sext 1 8 (.int 1 1)) with
  | some st => st.get "v" == some (.word 255) | none => false)
#guard (match applyInstr empty (some "v") (.sext 1 8 (.int 1 0)) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- `sext` reads the source width, not the written width: 300 at `i8`
-- reads as 44, which has its sign bit clear.
#guard (match applyInstr empty (some "v") (.sext 8 32 (.int 0 300)) with
  | some st => st.get "v" == some (.word 44) | none => false)
-- Narrowing `sext` masks to the destination width.
#guard (match applyInstr empty (some "v") (.sext 32 8 (.int 32 (2 ^ 32 - 1))) with
  | some st => st.get "v" == some (.word 255) | none => false)
-- A poison source stays poison under `sext`; `undef` reads as 0; an
-- unbound register rejects instead of taking the zero witness.
#guard (match applyInstr empty (some "v") (.sext 8 32 .poison) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.sext 8 32 .undef) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (applyInstr empty (some "v") (.sext 8 32 (.reg "missing"))).isNone
-- A register bound to poison defers to poison the same way.
#guard (match applyInstr { empty with regs := [("p", .poison)] } (some "v")
    (.sext 8 32 (.reg "p")) with
  | some st => st.get "v" == some .poison | none => false)

-- `nuw` poisons exactly when high bits are discarded: 300 at `i32` to
-- `i8` drops bits, 44 does not, and the flagless cast masks either way.
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 300) { nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 44) { nuw := true }) with
  | some st => st.get "v" == some (.word 44) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 300) {}) with
  | some st => st.get "v" == some (.word 44) | none => false)
-- `nsw` poisons exactly when the signed reading changes: 128 at `i32`
-- reads as 128, but at `i8` it reads as -128; 255 keeps its reading
-- (-1 at both widths) and 127 keeps its reading (127 at both).
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 128) { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 255) { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 127) { nsw := true }) with
  | some st => st.get "v" == some (.word 127) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 (-1 : Int)) { nsw := true }) with
  | some st => st.get "v" == some (.word 255) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 (-1 : Int)) {}) with
  | some st => st.get "v" == some (.word 255) | none => false)
-- Both flags together: each obligation binds on its own witness, and a
-- value satisfying both still truncates.
#guard (match applyInstr empty (some "v")
    (.trunc 32 8 (.int 32 300) { nsw := true, nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v")
    (.trunc 32 8 (.int 32 255) { nsw := true, nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v")
    (.trunc 32 8 (.int 32 127) { nsw := true, nuw := true }) with
  | some st => st.get "v" == some (.word 127) | none => false)
-- The flags are independent: 256 keeps its signed reading (0 at both
-- widths is wrong: 256 reads as 0 at `i8` but 256 at `i32`), so `nsw`
-- poisons it while `nuw` also poisons it; 44 satisfies both.
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 256) { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 256) { nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 44) { nsw := true, nuw := true }) with
  | some st => st.get "v" == some (.word 44) | none => false)
-- Poison stays poison under every flag combination; `undef` reads as 0
-- and satisfies both flags; an unbound register rejects outright.
#guard (match applyInstr empty (some "v") (.trunc 32 8 .poison { nsw := true, nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 .undef { nsw := true, nuw := true }) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (applyInstr empty (some "v") (.trunc 32 8 (.reg "missing") { nuw := true })).isNone
-- Widening `trunc` is the identity on the masked value for a nonnegative
-- source, but an `i8` 255 reads as -1 while the `i32` 255 reads as +255,
-- so `nsw` poisons the widening too.
#guard (match applyInstr empty (some "v") (.trunc 8 32 (.int 8 127) { nsw := true, nuw := true }) with
  | some st => st.get "v" == some (.word 127) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 8 32 (.int 8 255) { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)

-- The `nneg` promise binds at every source width, not only `i8`: at
-- `i1` only 0 is nonnegative, at `i32` the sign bit is `2 ^ 31`.
#guard (match applyInstr empty (some "v") (.zext 1 8 (.int 1 0) true) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.zext 1 8 (.int 1 1) true) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.zext 32 64 (.int 32 (2 ^ 31 - 1)) true) with
  | some st => st.get "v" == some (.word (2 ^ 31 - 1)) | none => false)
#guard (match applyInstr empty (some "v") (.zext 32 64 (.int 32 (2 ^ 31)) true) with
  | some st => st.get "v" == some .poison | none => false)
-- Without the promise the same sign-bit word masks through.
#guard (match applyInstr empty (some "v") (.zext 1 8 (.int 1 1) false) with
  | some st => st.get "v" == some (.word 1) | none => false)
-- Narrowing `zext` masks to the destination width: 300 at `i32` to
-- `i8` reads as 44 under either flag setting.
#guard (match applyInstr empty (some "v") (.zext 32 8 (.int 32 300) false) with
  | some st => st.get "v" == some (.word 44) | none => false)
#guard (match applyInstr empty (some "v") (.zext 32 8 (.int 32 300) true) with
  | some st => st.get "v" == some (.word 44) | none => false)

-- End to end: a flag-violating `trunc` poisons the returned value, so
-- no concrete word survives `runFn`, while the flagless cast returns 44.
private def program (i : Instr) : Fn :=
  { name := "f", params := [], ret := .i 32, blocks := [⟨"entry",
      [⟨some "%v", i⟩], .ret (some (.reg "%v"))⟩] }

private def start : Rt := { mem := { next := 1, blocks := [] } }

#guard ((runFn (program (.trunc 32 8 (.int 32 300) { nuw := true })) 2 start).map Scalar.concrete) == some none
#guard ((runFn (program (.trunc 32 8 (.int 32 300) {})) 2 start).map Scalar.concrete) == some (some 44)
#guard ((runFn (program (.sext 8 32 (.int 8 255))) 2 start).map Scalar.concrete) == some (some (2 ^ 32 - 1))
