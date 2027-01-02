import Solver.Llvm.Semantics

/-! Negative soundness tests for returned values the other negative suites do
not pin: `finish` reads a `ret` value at the function's declared return
width, so a literal too wide for that width is masked, an `undef` return
reads as word 0, and a poison or unbound return has no exit at all. A
register or argument return is not masked: it carries its stored word
through, which is the tampering axis a widened literal read would hide.
A void `ret none` still returns word 0, but a valued `ret` in a void
function reads at width 0 and collapses to 0 rather than carrying the
value through. End to end, `runEntry` rejects a tampered return register
and masks a tampered constant. Each rejection is paired with the
untampered return, so a checker that widens the literal read, drops the
mask, or treats poison as zero breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A literal return is read at the function's return width: an `i32`
-- literal of `2 ^ 32 + 7` in an `i32` function returns 7, not the raw
-- literal.
#guard (match finish empty (.i 32) (.ret (some (.int 32 (2 ^ 32 + 7)))) with
  | some (.done (.word 7)) => true | _ => false)
#guard (match finish empty (.i 32) (.ret (some (.int 32 42))) with
  | some (.done (.word 42)) => true | _ => false)
-- A register return carries its stored word through unmasked.
#guard (match finish { empty with regs := [("v", .word (2 ^ 32 + 7))] }
    (.i 32) (.ret (some (.reg "v"))) with
  | some (.done (.word w)) => w == 2 ^ 32 + 7 | _ => false)
-- A poison return defers to poison: the exit carries poison, never
-- word 0, and the word projection below drops it.
#guard (match finish empty (.i 32) (.ret (some .poison)) with
  | some (.done .poison) => true | _ => false)
-- An unbound return register likewise has no exit.
#guard (finish empty (.i 32) (.ret (some (.reg "missing")))).isNone
-- `undef` takes the zero witness.
#guard (match finish empty (.i 32) (.ret (some .undef)) with
  | some (.done (.word 0)) => true | _ => false)
-- `ret none` is word 0 at any return type.
#guard (match finish empty (.i 32) (.ret none) with
  | some (.done (.word 0)) => true | _ => false)
#guard (match finish empty .void (.ret none) with
  | some (.done (.word 0)) => true | _ => false)
-- A valued return in a void function reads at width 0: the value
-- collapses to 0 instead of leaking through the return type.
#guard (match finish empty .void (.ret (some (.int 32 42))) with
  | some (.done (.word 0)) => true | _ => false)
#guard (match finish empty .void (.ret (some (.int 32 0))) with
  | some (.done (.word 0)) => true | _ => false)

-- End to end: a tampered return register (poison, then unbound) rejects
-- the whole run, while the untampered register returns its word; a
-- tampered return constant is masked to the function width.
private def returns (v : Val) : Fn :=
  { name := "returns", params := [], ret := .i 32, blocks := [
      ⟨"entry", [], .ret (some v)⟩] }

example : runEntry (returns (.int 32 42)) 2 [] = some 42 := by decide
example : runEntry (returns (.int 32 (2 ^ 32 + 7))) 2 [] = some 7 := by decide
example : runEntry (returns .poison) 2 [] = none := by decide
example : runEntry (returns (.reg "missing")) 2 [] = none := by decide
example : runEntry (returns .undef) 2 [] = some 0 := by decide

-- A function whose entry block returns the bound argument: tampering the
-- argument binding (too few args) rejects, and the argument's stored
-- word is returned unmasked.
private def echo : Fn :=
  { name := "echo", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .ret (some (.arg 0))⟩] }

example : runEntry echo 2 [42] = some 42 := by decide
example : runEntry echo 2 [2 ^ 32 + 7] = some (2 ^ 32 + 7) := by decide
example : runEntry echo 2 [] = none := by decide
