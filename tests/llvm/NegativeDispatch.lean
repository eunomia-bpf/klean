import Solver.Llvm.Semantics

/-! Negative soundness tests for terminator dispatch the other negative
suites do not pin: `switch` case values and targets are matched in list
order at width 64 (first match wins, values are masked, a tampered case
value falls through to the default), a `cbr` condition is read at width 1
and an unbound or poison condition has no successor, a `br` to a label no
block defines never returns, `unreachable` and `callbr` have no
successor, and a `ret` of an unbound register rejects. Each rejection is
paired with the untampered terminator. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A `switch` matches the first case whose masked value equals the
-- selector: duplicating the value sends the selector to the first
-- target, and renaming the first case's value moves the match to the
-- second case rather than falling through.
#guard (match finish empty (.i 32) (.switch (.int 32 1) "d"
    [⟨1, "one"⟩, ⟨1, "uno"⟩]) with
  | some (.jump "one") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 32 1) "d"
    [⟨2, "two"⟩, ⟨1, "uno"⟩]) with
  | some (.jump "uno") => true | _ => false)
-- Case values are masked at width 64: `-1` is the top word, so it
-- matches selector `2^64 - 1` and not selector `1`.
#guard (match finish empty (.i 32) (.switch (.int 32 1) "d"
    [⟨-1, "top"⟩]) with
  | some (.jump "d") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 64 (2 ^ 64 - 1)) "d"
    [⟨-1, "top"⟩]) with
  | some (.jump "top") => true | _ => false)
-- A selector bound to a word no case names falls through to the
-- default; tampering the case value to the selector's word changes
-- the destination, so the untampered fallthrough is the rejection
-- witness for the tampered case.
#guard (match finish { empty with regs := [("s", .word 2)] } (.i 32)
    (.switch (.reg "s") "d" [⟨1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)
#guard (match finish { empty with regs := [("s", .word 2)] } (.i 32)
    (.switch (.reg "s") "d" [⟨2, "two"⟩]) with
  | some (.jump "two") => true | _ => false)
-- An unbound switch selector has no successor.
#guard (finish empty (.i 32) (.switch (.reg "missing") "d"
  [⟨1, "one"⟩])).isNone

-- A `cbr` condition is read at width 1 (see `controlWord`): the
-- register word is masked to its low bit, so `2` and `4` take the
-- else edge and `3` takes the true edge. The `word 4` guard is the
-- tampering witness for the unmasked reading, which would take the
-- true edge on any nonzero word.
#guard (match finish { empty with regs := [("c", .word 4)] } .void
    (.cbr (.reg "c") "a" "b") with
  | some (.jump "b") => true | _ => false)
#guard (match finish { empty with regs := [("c", .word 3)] } .void
    (.cbr (.reg "c") "a" "b") with
  | some (.jump "a") => true | _ => false)
#guard (match finish { empty with regs := [("c", .word 2)] } .void
    (.cbr (.reg "c") "a" "b") with
  | some (.jump "b") => true | _ => false)
#guard (match finish { empty with regs := [("c", .word 0)] } .void
    (.cbr (.reg "c") "a" "b") with
  | some (.jump "b") => true | _ => false)
#guard (finish empty .void (.cbr (.reg "missing") "a" "b")).isNone
-- Swapping the `cbr` targets swaps the destination for the same
-- condition: dispatch follows argument order, not label meaning.
#guard (match finish { empty with regs := [("c", .word 1)] } .void
    (.cbr (.reg "c") "yes" "no") with
  | some (.jump "yes") => true | _ => false)
#guard (match finish { empty with regs := [("c", .word 1)] } .void
    (.cbr (.reg "c") "no" "yes") with
  | some (.jump "no") => true | _ => false)

-- `unreachable` and `callbr` have no successor, and a `ret` of an
-- unbound register rejects instead of returning a default word.
#guard (finish empty (.i 32) .unreachable).isNone
#guard (finish empty (.i 32)
  (.callbr ⟨.fn "f", [], some (.i 32), false⟩ "t" ["o"])).isNone
#guard (finish empty (.i 32) (.ret (some (.reg "missing")))).isNone
#guard (match finish empty (.i 32) (.ret (some (.int 32 7))) with
  | some (.done (.word 7)) => true | _ => false)

-- End to end: a dispatch on the argument. The untampered switch
-- returns 10, 20 or 30; tampering the `1` case's value to `2` makes
-- input `1` fall through to the default and input `2` take the case.
private def dispatch (one : Int) : Fn :=
  { name := "dispatch", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .switch (.arg 0) "def" [⟨0, "zero"⟩, ⟨one, "one"⟩]⟩,
      ⟨"zero", [], .ret (some (.int 32 10))⟩,
      ⟨"one", [], .ret (some (.int 32 20))⟩,
      ⟨"def", [], .ret (some (.int 32 30))⟩] }
example : runEntry (dispatch 1) 5 [0] = some 10 := by decide
example : runEntry (dispatch 1) 5 [1] = some 20 := by decide
example : runEntry (dispatch 1) 5 [2] = some 30 := by decide
example : runEntry (dispatch 2) 5 [1] = some 30 := by decide
example : runEntry (dispatch 2) 5 [2] = some 20 := by decide
-- A branch to a label no block defines never returns, while the
-- untampered branch to the defining block returns its word.
private def ghostFn : Fn :=
  { name := "ghost", params := [], ret := .i 32,
    blocks := [⟨"entry", [], .br "ghost"⟩] }
example : runEntry ghostFn 3 [] = none := by decide
private def hitFn : Fn :=
  { name := "hit", params := [], ret := .i 32,
    blocks := [⟨"entry", [], .br "done"⟩,
      ⟨"done", [], .ret (some (.int 32 7))⟩] }
example : runEntry hitFn 3 [] = some 7 := by decide
private def deadFn : Fn :=
  { name := "dead", params := [], ret := .i 32,
    blocks := [⟨"entry", [], .unreachable⟩] }
example : runEntry deadFn 3 [] = none := by decide
private def unboundFn : Fn :=
  { name := "unbound", params := [], ret := .i 32,
    blocks := [⟨"entry", [], .cbr (.reg "c") "yes" "no"⟩,
      ⟨"yes", [], .ret (some (.int 32 1))⟩,
      ⟨"no", [], .ret (some (.int 32 2))⟩] }
example : runEntry unboundFn 3 [] = none := by decide
private def boundFn : Fn :=
  { name := "bound", params := [], ret := .i 32,
    blocks := [⟨"entry", [⟨some "c", .binop .add {} 32 (.int 32 1) (.int 32 0)⟩],
      .cbr (.reg "c") "yes" "no"⟩,
      ⟨"yes", [], .ret (some (.int 32 1))⟩,
      ⟨"no", [], .ret (some (.int 32 2))⟩] }
example : runEntry boundFn 3 [] = some 1 := by decide
