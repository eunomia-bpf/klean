import Solver.Llvm.Effect

/-! Unsupported placeholders must not execute as successful steps. -/

open Klean.Llvm

private def program (i : Instr) : Fn :=
  { name := "f", params := [], ret := .i 64, blocks := [⟨"entry",
      [⟨some "%p", .alloca (.i 64) none⟩,
       ⟨none, .store (.i 64) (.reg "%p") (.int 64 7) 0⟩,
       ⟨some "%old", i⟩], .ret (some (.reg "%old"))⟩] }

private def start : Rt := { mem := { next := 1, blocks := [] } }

#guard (runFn (program (.load (.i 64) (.reg "%p") 0)) 2 start).map Scalar.concrete
  == some (some 7)
#guard (runFn (program (.extram "other" 0 .undef .undef)) 2 start).isNone
-- Aggregate members are arbitrary: the choice, not the operand, decides.
#guard (runFn (program (.insertvalue .undef (.int 64 1) 0)) 2
    { start with choices := fun _ => 6 }).map Scalar.concrete == some (some 3)
#guard (Effect.runLocal (program (.extram "other" 0 .undef .undef)) 2 start).isNone
