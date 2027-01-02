import Solver.Llvm.Semantics
import Solver.Llvm.Poison

open Klean.Llvm Klean.Llvm.Poison

/-! A `callbr` terminator runs an assembly template whose destination and
effects are not modeled, so the word evaluator gives it no result instead
of jumping to the fallthrough label. -/

def callbrFn : Fn :=
  { name := "callbrFn", params := [], ret := .i 32, blocks := [
      ⟨"entry", [], .callbr ⟨.asm "call foo" false, [], some (.i 32), false⟩ "taken" "fall"⟩,
      ⟨"taken", [], .ret (some (.int 32 1))⟩,
      ⟨"fall", [], .ret (some (.int 32 2))⟩] }

/-- No run returns the fallthrough value. -/
example : runEntryValue callbrFn 4 [] = none := rfl

/-- The terminator itself has no exit, for either state. -/
example : finish { mem := Mem.empty } (.i 32)
    (.callbr ⟨.asm "call foo" false, [], some (.i 32), false⟩ "taken" "fall") = none := rfl

/-- A plain branch to the same label still jumps. -/
example : finish { mem := Mem.empty } (.i 32) (.br "fall") = some (.jump "fall") := rfl

/-- No state and no fuel runs the entry block. -/
example (fuel : Nat) (r : Rt) : runFn callbrFn fuel r "entry" = none := by
  cases fuel with
  | zero => rfl
  | succ _ => simp [runFn, runBlock, callbrFn, finish]

/- So a `callbr` function also runs below itself vacuously. -/
example (fuel : Nat) {r t : Rt} (_h : StateBelow r t) :
    Forward Below (runFn callbrFn fuel r "entry") (runFn callbrFn fuel t "entry") := by
  intro v run
  rw [show runFn callbrFn fuel r "entry" = none by
    cases fuel with
    | zero => rfl
    | succ _ => simp [runFn, runBlock, callbrFn, finish]] at run
  exact absurd run (by simp)
