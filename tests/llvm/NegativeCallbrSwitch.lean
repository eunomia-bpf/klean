import Solver.Llvm.Semantics

/-! Negative soundness tests for `callbr` destinations and `switch`
selectors the main negative suites do not pin: a `callbr` has no
successor whatever its fallthrough and indirect labels, a poison or
unbound switch selector has no successor while an `undef` selector
falls through to the default, a switch case whose value matches only
after masking is not taken by an unmasked reading, and an `extram`
instruction blocks the block instead of binding a default word. Each
rejection is a kernel computation paired with the untampered case. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A `callbr` never produces a successor, even when the fallthrough
-- label names a block and the indirect list is nonempty: the template
-- chooses the destination, so no label may be taken as a default.
#guard (finish empty (.i 32)
  (.callbr ⟨.fn "f", [], some (.i 32), false⟩ "next" ["other"])).isNone
#guard (finish empty (.i 32)
  (.callbr ⟨.asm "jmp ${0:l}" true, [], none, false⟩ "next" ["other"])).isNone
#guard (finish empty (.i 32)
  (.callbr ⟨.fn "f", [], some (.i 32), false⟩ "next" [])).isNone
-- End to end: the fallthrough block is not taken, so the function
-- never returns through it, while an ordinary branch to the same
-- block returns its word.
private def callbrFn : Fn :=
  { name := "callbr", params := [], ret := .i 32, blocks := [
      ⟨"entry", [], .callbr ⟨.fn "f", [], some (.i 32), false⟩ "done" ["alt"]⟩,
      ⟨"done", [], .ret (some (.int 32 7))⟩,
      ⟨"alt", [], .ret (some (.int 32 9))⟩] }
example : runEntry callbrFn 3 [] = none := by decide
private def brFn : Fn :=
  { name := "br", params := [], ret := .i 32, blocks := [
      ⟨"entry", [], .br "done"⟩,
      ⟨"done", [], .ret (some (.int 32 7))⟩] }
example : runEntry brFn 3 [] = some 7 := by decide

-- A poison switch selector has no successor, whether written
-- directly or bound in a register; an `undef` selector reads as word
-- 0 and falls through to the default.
#guard (finish empty (.i 32) (.switch .poison "d" [⟨1, "one"⟩])).isNone
#guard (finish { empty with regs := [("s", .poison)] } (.i 32)
  (.switch (.reg "s") "d" [⟨1, "one"⟩])).isNone
#guard (match finish empty (.i 32) (.switch .undef "d" [⟨1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)
-- An unbound switch selector has no successor, and a selector bound
-- to the default's word still takes no case.
#guard (finish empty (.i 32) (.switch (.reg "missing") "d"
  [⟨1, "one"⟩])).isNone
#guard (match finish { empty with regs := [("s", .word 0)] } (.i 32)
    (.switch (.reg "s") "d" [⟨1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)

-- Case values are matched at width 64 after masking: `-1` is the
-- top word, so it matches the top-word selector and not selector 1.
#guard (match finish empty (.i 32) (.switch (.int 32 1) "d"
    [⟨-1, "top"⟩]) with
  | some (.jump "d") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 64 (2 ^ 64 - 1)) "d"
    [⟨-1, "top"⟩]) with
  | some (.jump "top") => true | _ => false)

-- An `extram` instruction blocks the whole block: no default word is
-- bound, so a following return of that register rejects, while the
-- untampered instruction binds its word and the return succeeds.
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "v", .extram "unsupported" 0 .undef .undef⟩],
      .ret (some (.reg "v"))⟩] } 1 [] = none := by decide
example : runEntry { name := "ok", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "v", .binop .add {} 32 (.int 32 1) (.int 32 0)⟩],
      .ret (some (.reg "v"))⟩] } 1 [] = some 1 := by decide
-- A block whose only instruction is `extram` never reaches its
-- terminator, even when the terminator is an unconditional branch.
example : runEntry { name := "xb", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "v", .extram "unsupported" 0 .undef .undef⟩],
      .br "done"⟩,
    ⟨"done", [], .ret (some (.int 32 7))⟩] } 2 [] = none := by decide
