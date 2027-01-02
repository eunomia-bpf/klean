import Solver.Llvm.Semantics

/-! Negative soundness tests for narrow `switch` dispatch the other negative
suites do not pin: `finish` reads its selector at 64 bits and holds
registers unmasked, so a narrow selector is sound only because the
extractor inserts a trunc step that binds the narrowed word before
dispatch. An `i8` selector stored as 256 must reach the zero case only
through that step, an `i1` selector stored as 3 must reach the one case,
and a case written past its width matches nothing in `finish` (the
parser masks it, the evaluator does not). Each tampered width or operand
is paired with the untampered case, so a dispatch on the stored word, a
missing narrowing, or a guessed operand breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- The trunc step narrows the stored word: 256 becomes 0 at `i8`, so the
-- zero case wins; without the step the full word matches no case.
private def narrow8 (_stored : Word) : Fn :=
  { name := "narrow8", params := [("b", .i 8)], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "#switch.entry", .trunc 64 8 (.reg "b")⟩],
      .switch (.reg "#switch.entry") "d" [⟨0, "zero"⟩, ⟨255, "neg"⟩]⟩,
    ⟨"d", [], .ret (some (.int 32 0))⟩,
    ⟨"zero", [], .ret (some (.int 32 1))⟩,
    ⟨"neg", [], .ret (some (.int 32 2))⟩] }
example : runEntry (narrow8 256) 3 [256] = some 1 := by decide
example : runEntry (narrow8 255) 3 [255] = some 2 := by decide
-- `finish` alone reads the stored word at 64 bits: without the trunc
-- step, 256 matches neither case and falls through to the default.
#guard (match finish { empty with regs := [("b", .word 256)] } (.i 32)
    (.switch (.reg "b") "d" [⟨0, "zero"⟩, ⟨255, "neg"⟩]) with
  | some (.jump "d") => true | _ => false)
-- The trunc step narrows `i1` the same way: 3 becomes 1, 2 becomes 0.
private def narrow1 (_stored : Word) : Fn :=
  { name := "narrow1", params := [("c", .i 1)], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "#switch.entry", .trunc 64 1 (.reg "c")⟩],
      .switch (.reg "#switch.entry") "d" [⟨1, "one"⟩]⟩,
    ⟨"d", [], .ret (some (.int 32 0))⟩,
    ⟨"one", [], .ret (some (.int 32 1))⟩] }
example : runEntry (narrow1 3) 3 [3] = some 1 := by decide
example : runEntry (narrow1 2) 3 [2] = some 0 := by decide
#guard (match finish { empty with regs := [("c", .word 3)] } (.i 32)
    (.switch (.reg "c") "d" [⟨1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)
-- A case value written past the width matches nothing in `finish`: the
-- parser masks `i8 256` to case 0, but a raw case 256 never equals a
-- selector word narrowed to 0. The tampering is the case, not the step.
#guard (match finish { empty with regs := [("b", .word 0)] } (.i 32)
    (.switch (.reg "b") "d" [⟨256, "zero"⟩]) with
  | some (.jump "d") => true | _ => false)
#guard (match finish { empty with regs := [("c", .word 0)] } (.i 32)
    (.switch (.reg "c") "d" [⟨2, "zero"⟩]) with
  | some (.jump "d") => true | _ => false)
-- The selector itself is not guessed: an unbound register rejects
-- instead of taking the default, with or without the trunc step.
#guard (finish empty (.i 32)
  (.switch (.reg "missing") "d" [⟨0, "zero"⟩])).isNone
#guard (applyInstr empty (some "#switch.entry")
    (.trunc 64 8 (.reg "missing"))).isNone
-- A `glob` selector dispatches on the address the state assigns it, not
-- on word 0: with the oracle naming address 7, case 7 wins over the
-- zero case, and case 0 does not.
#guard (match finish { empty with globalAddr := fun _ => 7 } (.i 32)
    (.switch (.glob "g") "d" [⟨7, "named"⟩, ⟨0, "zero"⟩]) with
  | some (.jump "named") => true | _ => false)
#guard (match finish { empty with globalAddr := fun _ => 7 } (.i 32)
    (.switch (.glob "g") "d" [⟨0, "zero"⟩]) with
  | some (.jump "d") => true | _ => false)
-- An empty case table always takes the default: no case can match, so
-- a selector that would match a written case still falls through.
#guard (match finish empty (.i 32) (.switch (.int 32 1) "d" []) with
  | some (.jump "d") => true | _ => false)
#guard (match finish { empty with regs := [("b", .word 255)] } (.i 32)
    (.switch (.reg "b") "d" []) with
  | some (.jump "d") => true | _ => false)
