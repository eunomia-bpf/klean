import Solver.Llvm.Effect

/-! Negative soundness tests for `fence` (and its sibling unmodelled
atomic operations): the extractor lowers a fence to `Instr.extram`, so a
fence must produce no state at all — never an identity step that silently
drops the ordering claim. Each rejection is paired with the untampered
alloca/store/load neighbour, which executes normally. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A fence binds nothing and changes nothing: it is rejected outright,
-- whether it names a result or not. The same state accepts a load
-- neighbour, so the rejection is attributable to the fence alone.
#guard (applyInstr empty (some "v") (.extram "fence" 0 .undef .undef)).isNone
#guard (applyInstr empty none (.extram "fence" 0 .undef .undef)).isNone
#guard (applyInstr empty (some "v") (.extram "atomicrmw" 64 (.int 64 1) .undef)).isNone
#guard (applyInstr empty (some "v") (.extram "cmpxchg" 64 (.int 64 0) (.int 64 1))).isNone

private def program (i : Instr) : Fn :=
  { name := "f", params := [], ret := .i 64, blocks := [⟨"entry",
      [⟨some "%p", .alloca (.i 64) none⟩,
       ⟨none, .store (.i 64) (.reg "%p") (.int 64 7) 0⟩,
       ⟨some "%old", i⟩], .ret (some (.reg "%old"))⟩] }

private def start : Rt := { mem := { next := 1, blocks := [] } }

-- The untampered load returns the stored word through `runFn`.
#guard (runFn (program (.load (.i 64) (.reg "%p") 0)) 2 start).map Scalar.concrete
  == some (some 7)
-- A fence in the same slot stops the whole function: no return value is
-- produced, even with fuel to spare.
#guard (runFn (program (.extram "fence" 0 .undef .undef)) 2 start).isNone
#guard (runFn (program (.extram "fence" 0 .undef .undef)) 5 start).isNone
-- The sibling unmodelled atomics stop the function the same way.
#guard (runFn (program (.extram "atomicrmw" 64 (.int 64 1) .undef)) 2 start).isNone

-- Private replay (`runLocal`) admits only private accesses, so the
-- alloca/store prefix above faults at admission before a fence is
-- reached. Use a scalar-only prefix with a return value independent of
-- the candidate: removing the candidate or replacing it with a
-- successful instruction still returns the prefix word.
private def privateProgram (i : Instr) : Fn :=
  { name := "f", params := [], ret := .i 64, blocks := [⟨"entry",
      [⟨some "%base", .binop .add {} 64 (.int 64 3) (.int 64 4)⟩,
       ⟨some "%old", i⟩], .ret (some (.reg "%base"))⟩] }

-- Same-shape scalar control accepted by both executors.
#guard (runFn (privateProgram (.binop .add {} 64 (.int 64 1) (.int 64 2))) 2 start).map Scalar.concrete
  == some (some 7)
#guard (Effect.runLocal (privateProgram (.binop .add {} 64 (.int 64 1) (.int 64 2))) 2 start).map Scalar.concrete
  == some (some 7)
-- A fence stops private replay in the same slot, even with fuel to spare.
#guard (Effect.runLocal (privateProgram (.extram "fence" 0 .undef .undef)) 2 start).isNone
#guard (Effect.runLocal (privateProgram (.extram "fence" 0 .undef .undef)) 5 start).isNone
-- The sibling unmodelled atomics stop private replay the same way.
#guard (Effect.runLocal (privateProgram (.extram "atomicrmw" 64 (.int 64 1) .undef)) 2 start).isNone
#guard (Effect.runLocal (privateProgram (.extram "cmpxchg" 64 (.int 64 0) (.int 64 1))) 2 start).isNone
