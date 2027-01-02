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

-- Private replay needs a prefix it admits: a scalar-only block, and a
-- return value that does not depend on the candidate's result register.
-- Removing the candidate or replacing it with a successful instruction
-- still returns the prefix word, so the refusal below is attributable
-- to the unsupported instruction alone.
private def privateProgram (i : Instr) : Fn :=
  { name := "f", params := [], ret := .i 64, blocks := [⟨"entry",
      [⟨some "%base", .binop .add {} 64 (.int 64 3) (.int 64 4)⟩,
       ⟨some "%old", i⟩], .ret (some (.reg "%base"))⟩] }

-- Same-shape scalar control accepted by both executors.
#guard (runFn (privateProgram (.binop .add {} 64 (.int 64 1) (.int 64 2))) 2 start).map Scalar.concrete
  == some (some 7)
#guard (Effect.runLocal (privateProgram (.binop .add {} 64 (.int 64 1) (.int 64 2))) 2 start).map Scalar.concrete
  == some (some 7)
#guard (runFn (privateProgram (.extram "other" 0 .undef .undef)) 2 start).isNone
#guard (Effect.runLocal (privateProgram (.extram "other" 0 .undef .undef)) 2 start).isNone
#guard (Effect.runLocal (privateProgram (.extram "other" 0 .undef .undef)) 5 start).isNone
