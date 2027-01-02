import Solver.Llvm.Semantics

/-! Negative soundness tests for terminators and instructions the scalar
replay does not model: a `callbr` or `unreachable` terminator, and an
`extram` instruction standing where an `invoke`, `landingpad`, `resume`,
`indirectbr` or atomic instruction was extracted, must produce no
successor and no result. A call with no oracle entry is rejected the
same way, while a plain branch to a defined block still returns its
word. Each rejection is paired with the modelled neighbour, so a
relaxation of `finish`, `applyInstr` or the block lookup breaks this
file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A `callbr` terminator has no modelled successor: the assembly
-- template chooses the destination and may have effects, so neither the
-- fallthrough nor any listed target is a sound default.
#guard (finish empty (.i 32)
  (.callbr ⟨.fn "asm", [], some (.i 32), false⟩ "t" ["f"])).isNone
-- `unreachable` has no successor either.
#guard (finish empty (.i 32) .unreachable).isNone
-- The same `finish` still dispatches a plain branch.
#guard (match finish empty (.i 32) (.br "done") with
  | some (.jump "done") => true | _ => false)

-- An `extram` instruction in the entry block rejects the whole run:
-- the block never reaches its return, even with fuel to spare.
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "r", .extram "other" 0 .undef .undef⟩],
      .ret (some (.int 32 7))⟩] } 3 [] = none := by decide
-- A returning call with no oracle entry rejects the same way: the
-- result register is never bound by a guessed word.
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [⟨some "r", .call ⟨.fn "f", [], some (.i 32), false⟩⟩],
      .ret (some (.reg "r"))⟩] } 3 [] = none := by decide

-- The untampered entry block: a plain branch to a defined block
-- returns its word, so the rejections above are attributable to the
-- unmodelled terminator or instruction, not to the run shape.
example : runEntry { name := "x", params := [], ret := .i 32, blocks := [
    ⟨"entry", [], .br "done"⟩,
    ⟨"done", [], .ret (some (.int 32 7))⟩] } 3 [] = some 7 := by decide
