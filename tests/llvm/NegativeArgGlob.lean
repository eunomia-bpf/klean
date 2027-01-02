import Solver.Llvm.Semantics

/-! Negative soundness tests for the remaining operand kinds the other
negative suites do not pin: an `.arg` index past the supplied argument
list, a `.glob` used as a pointer or a word, and `.unit` as a value or a
pointer. An out-of-range argument rejects outright instead of defaulting
to word 0, a global names a symbolic allocation identity rather than the
null word, and `.unit` reads as word 0 only where a word is read, never
as a live allocation. Each rejection is paired with the untampered
operand. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- An `.arg` past the supplied list rejects instead of defaulting to 0:
-- with one argument, index 1 has no value at all.
#guard (applyInstr { empty with args := [7] } (some "v")
  (.binop .add {} 32 (.arg 1) (.int 32 0))).isNone
-- The in-range argument reads the supplied word, so the rejection above
-- is attributable to the missing index, not to the `binop`.
#guard (match applyInstr { empty with args := [7] } (some "v")
    (.binop .add {} 32 (.arg 0) (.int 32 0)) with
  | some st => st.get "v" == some (.word 7) | none => false)
-- The same missing index rejects through a `phi` and a `select` too, not
-- only through arithmetic: both read their operands unconditionally.
#guard (applyInstr { empty with args := [], pred := "entry" } (some "v")
  (.phi (.i 32) [(.arg 0, "entry")])).isNone
#guard (applyInstr { empty with args := [] } (some "v")
  (.select (.arg 0) (.i 32) (.int 32 1) (.int 32 2))).isNone
-- A function called with fewer arguments than the body reads rejects
-- end to end, while the full call returns the second argument.
private def twoArgs : Fn :=
  { name := "twoArgs", params := [("a", .i 32), ("b", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [⟨some "v", .binop .add {} 32 (.arg 0) (.arg 1)⟩],
        .ret (some (.reg "v"))⟩] }
example : runEntry twoArgs 4 [3] = none := by decide
example : runEntry twoArgs 4 [3, 4] = some 7 := by decide
-- A missing argument in a terminator rejects as well: `ret` reads its
-- operand, and `cbr` needs a concrete word to choose a successor.
#guard (finish { empty with args := [] } (.i 32) (.ret (some (.arg 0)))).isNone
#guard (finish { empty with args := [] } (.i 32) (.cbr (.arg 0) "a" "b")).isNone
#guard (match finish { empty with args := [0] } (.i 32) (.cbr (.arg 0) "a" "b") with
  | some (.jump "b") => true | _ => false)
-- The condition is read at the terminator's i1 width, so an argument of
-- 2 masks to 0 and takes the false arm, not the true one.
#guard (match finish { empty with args := [1] } (.i 32) (.cbr (.arg 0) "a" "b") with
  | some (.jump "a") => true | _ => false)
#guard (match finish { empty with args := [2] } (.i 32) (.cbr (.arg 0) "a" "b") with
  | some (.jump "b") => true | _ => false)

-- A `.glob` names a symbolic allocation: it is never the null word, so
-- the pointer comparison distinguishes it from `.null` and `.undef`.
#guard (match applyInstr empty (some "c") (.icmp .eq .ptr (.glob "g") .null) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ne .ptr (.glob "g") .null) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq .ptr (.glob "g") (.glob "g")) with
  | some st => st.get "c" == some (.word 1) | none => false)
-- Two distinct globals are distinct allocations: equality fails, even
-- though both are read as words.
#guard (match applyInstr empty (some "c") (.icmp .eq .ptr (.glob "g") (.glob "h")) with
  | some st => st.get "c" == some (.word 0) | none => false)
-- A global is a word only through its address: loading through it rejects
-- because no allocation of that identity exists, and a pointer equality
-- against a fresh `alloca` rejects the same way.
#guard (applyInstr empty (some "v") (.load (.i 32) (.glob "g") 4)).isNone
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st (some "c") (.icmp .eq .ptr (.reg "p") (.glob "g")) with
      | some st' => st'.get "c" == some (.word 0) | none => false
  | none => false)

-- `.unit` reads as word 0 in a word position: it compares equal to
-- `.null` and `0`, and a store of it writes a zero word.
#guard (match applyInstr empty (some "c") (.icmp .eq 32 .unit (.int 32 0)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq .ptr .unit .null) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr { mem := (Mem.empty.alloc 4).1, regs := [("p", .word (ptrOf 1 0))] }
    none (.store (.i 32) (.reg "p") .unit 4) with
  | some st => match applyInstr st (some "r") (.load (.i 32) (.reg "p") 4) with
      | some st' => st'.get "r" == some (.word 0) | none => false
  | none => false)
-- `.unit` is not an allocation: loading through it rejects, and it has
-- no `ptrtoint` address distinct from the flat word 0.
#guard (applyInstr empty (some "v") (.load (.i 32) .unit 4)).isNone
#guard (match applyInstr empty (some "v") (.ptrtoint 64 .unit) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- `freeze` of `.unit` freezes the word 0, not an arbitrary choice: the
-- cursor advances but the value stays 0 regardless of the witness.
#guard (match applyInstr { empty with choices := fun _ => 300 } (some "v")
    (.freeze (.i 8) .unit) with
  | some st => st.get "v" == some (.word 0) | none => false)
