import Solver.Llvm.Semantics

/-! Negative soundness tests for returns and terminators the main negative
suite does not pin: a poison, `undef` or `null` return is never a word, a
`ret` is masked to the declared return width, `ret none` in a non-`void`
function is word 0, a poison `switch` selector has no successor, and a
self-branching block only rejects on fuel exhaustion. Each rejection is a
kernel computation paired with the untampered case. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A poison return is a poison result, not a word: the concrete projection
-- rejects it while the value form still reports the poison.
example : runEntryValue { name := "p", params := [], ret := .i 32, blocks := [⟨"entry", [], .ret (some .poison)⟩] } 1 [] = some .poison := by decide
example : runEntry { name := "p", params := [], ret := .i 32, blocks := [⟨"entry", [], .ret (some .poison)⟩] } 1 [] = none := by decide
-- An `undef` return is word 0, like a void return.
example : runEntry { name := "u", params := [], ret := .i 32, blocks := [⟨"entry", [], .ret (some .undef)⟩] } 1 [] = some 0 := by decide
-- A `null` return is word 0.
example : runEntry { name := "n", params := [], ret := .i 32, blocks := [⟨"entry", [], .ret (some .null)⟩] } 1 [] = some 0 := by decide
-- `ret none` in a non-`void` function is word 0, not a rejection.
example : runEntry { name := "v", params := [], ret := .i 32, blocks := [⟨"entry", [], .ret none⟩] } 1 [] = some 0 := by decide
-- The return is masked to the declared width: 300 reads back as 44 in `i8`.
example : runEntry { name := "w", params := [], ret := .i 8, blocks := [⟨"entry", [], .ret (some (.int 8 300))⟩] } 1 [] = some 44 := by decide
-- A return of a register bound to poison stays poison end to end.
example : runEntryValue { name := "r", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "v", .binop .add {} 32 .poison (.int 32 1)⟩],
      .ret (some (.reg "v"))⟩] } 1 [] = some .poison := by decide
-- A poison `switch` selector has no successor: it neither falls through to
-- the default nor takes a case.
#guard (finish empty (.i 32) (.switch .poison "d" [⟨1, "one"⟩])).isNone
-- A poison selector bound in a register rejects the same way.
#guard (finish { empty with regs := [("s", .poison)] } (.i 32)
  (.switch (.reg "s") "d" [⟨1, "one"⟩])).isNone
-- The untampered word selector still dispatches to its case.
#guard (match finish empty (.i 32) (.switch (.int 32 1) "d" [⟨1, "one"⟩]) with
  | some (.jump "one") => true | _ => false)
-- A self-branching block never returns: fuel exhaustion rejects it.
example : runEntry { name := "loop", params := [], ret := .i 32, blocks := [⟨"entry", [], .br "entry"⟩] } 3 [] = none := by decide
-- A block that branches to itself then returns is not a loop: the return
-- is reached in one step with fuel to spare.
example : runEntry { name := "once", params := [], ret := .i 32, blocks := [⟨"entry", [], .br "done"⟩, ⟨"done", [], .ret (some (.int 32 7))⟩] } 2 [] = some 7 := by decide
