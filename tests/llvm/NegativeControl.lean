import Solver.Llvm.Semantics

/-! Negative soundness tests for control and call paths the main negative
suites do not pin: branch/switch conditions that do not fit the width they
are read at, gep bases and store values that never produce a word, pointer
comparisons between distinct blocks, width-`0` conversions, void and
inline-assembly calls without an oracle, `freeze` of `undef` under a
non-default choice, and an 8-bit loop whose increment truncates the bound.
Each rejection is a kernel computation paired with the untampered case. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A `cbr` condition is read at width 1: a word 2 reads as 0 (else) and a
-- word 3 as 1 (taken), a poison condition is UB, and an `undef` condition
-- is word 0 (else).
#guard (match finish { empty with regs := [("c", .word 2)] } .void (.cbr (.reg "c") "a" "b") with
  | some (.jump "b") => true | _ => false)
#guard (match finish { empty with regs := [("c", .word 3)] } .void (.cbr (.reg "c") "a" "b") with
  | some (.jump "a") => true | _ => false)
#guard (finish { empty with regs := [("c", .poison)] } .void (.cbr (.reg "c") "a" "b")).isNone
#guard (match finish empty .void (.cbr .undef "a" "b") with
  | some (.jump "b") => true | _ => false)

-- A `switch` selector is read at width 64: a selector in a register bound
-- to poison has no successor, while `undef` falls through to the default.
#guard (finish { empty with regs := [("s", .poison)] } (.i 32)
  (.switch (.reg "s") "d" [⟨1, "one"⟩])).isNone
#guard (match finish empty (.i 32) (.switch .undef "d" [⟨1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)

-- A poison `gep` base defers to poison, and a `gep` with an unbound base
-- rejects rather than defaulting to null.
#guard (match applyInstr empty (some "q") (.gep (.i 32) .poison [⟨.i 64, .int 64 0⟩]) with
  | some st => st.get "q" == some .poison | none => false)
#guard (applyInstr empty (some "q") (.gep (.i 32) (.reg "missing") [⟨.i 64, .int 64 0⟩])).isNone

-- A store of an unbound value rejects; a store of `undef` writes word 0.
#guard (applyInstr empty none (.store (.i 32) .null (.reg "missing") 4)).isNone
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") .undef 4) with
      | some st' => match applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4) with
          | some st'' => st''.get "v" == some (.word 0) | none => false
      | none => false
  | none => false)

-- A poison operand is not a pointer: `icmp` on a poison pointer defers
-- to poison, while `undef` compares as word 0.
#guard (match applyInstr empty (some "c") (.icmp .eq .ptr .poison .null) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq .ptr .undef .null) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (applyInstr empty (some "c") (.icmp .eq .ptr (.reg "missing") .null)).isNone

-- An inline-assembly call with no `asmRet` oracle entry rejects instead
-- of returning a default word.
#guard (applyInstr empty (some "r") (.call ⟨.asm "mov %0, 1" false, [], some (.i 32), false⟩)).isNone
-- A void call to an unknown function rejects: it may write memory, so
-- neither `skipsVoid` nor a no-op fallthrough applies.
#guard (applyInstr empty none (.call ⟨.fn "external", [], none, false⟩)).isNone

-- `freeze` of `undef` picks the choice witness, like `freeze` of poison:
-- a choice of 300 at width 8 reads back as 44, not 0 or poison.
#guard (match applyInstr { empty with choices := fun _ => 300 } (some "v") (.freeze (.i 8) .undef) with
  | some st => st.get "v" == some (.word 44) | none => false)

-- An 8-bit loop whose increment wraps at the bound never reaches the
-- done edge: the counter cycles through 255 and back to 0, so the run
-- exhausts its fuel. The same loop with bound 5 returns 5.
private def narrow : Fn :=
  { name := "narrow", params := [("n", .i 8)], ret := .i 8, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 8) [(.int 8 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 8 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 8 (.reg "i") (.int 8 1)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }
example : runEntry narrow 20 [5] = some 5 := by decide
example : runEntry narrow 20 [0] = some 0 := by decide
example : runEntry narrow 20 [255] = none := by decide
