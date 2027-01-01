import Solver.Llvm.Poison

open Klean.Llvm Klean.Llvm.Poison

/- A poisoned dividend over minus one is immediate undefined behavior. -/
example : evalBinary .sdiv {} 32 .poison (.word (2 ^ 32 - 1)) = none := rfl
example : evalBinary .srem {} 32 .poison (.word (2 ^ 32 - 1)) = none := rfl
example : evalBinary .sdiv {} 32 .poison (.word 3) = some .poison := rfl
example : evalBinary .udiv {} 32 .poison (.word (2 ^ 32 - 1)) = some .poison := rfl

/-- The second argument only feeds the arm that is not selected. -/
def pick : Fn :=
  { name := "pick", params := [("c", .i 1), ("x", .i 32)], ret := .i 32,
    blocks := [{ label := "entry",
                 body := [⟨some "r", .select (.reg "c") (.i 32) (.int 32 7) (.reg "x")⟩],
                 term := .ret (some (.reg "r")) }] }

def start : Rt := { mem := Mem.empty, regs := [("c", .word 1), ("x", .poison)] }

/-- One run with `x` poisoned covers every value of `x`. -/
example (x : Word) : runFn pick 1 (start.set "x" (.word x)) = some (.word 7) :=
  result_independent (f := pick) rfl (StateBelow.concretize start "x" (.word x) rfl) rfl

/- An unbound arm is rejected even when the condition is poison. -/
example : applyInstr { mem := Mem.empty } none
    (.select .poison (.i 32) (.reg "missing") (.int 32 0)) = none := rfl
