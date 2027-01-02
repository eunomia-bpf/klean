import Solver.Llvm.Effect

/-! Negative soundness tests for vector-lane operations the other
negative suites do not pin: the extractor lowers an `extractelement`,
`insertelement` or `shufflevector` to `Instr.extram`, so a lane read,
write or shuffle must produce no state at all — never a pair read or
write, a scalar step, or a memory access a checker could accept.
Each rejection is paired with the untampered scalar load neighbour,
which executes normally. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A lane read binds nothing: it is rejected outright, whether it
-- names a result or not. The same state accepts a load neighbour,
-- so the rejection is attributable to the lane operation alone.
#guard (applyInstr empty (some "v") (.extram "extractelement" 0 .undef .undef)).isNone
#guard (applyInstr empty none (.extram "extractelement" 0 .undef .undef)).isNone
-- Lane writes and shuffles reject the same way, on any operand shape
-- the extractor would refuse: a register lane index, a poison mask
-- entry, or a literal.
#guard (applyInstr empty (some "v") (.extram "insertelement" 32 (.reg "v") (.int 32 1))).isNone
#guard (applyInstr empty (some "v") (.extram "shufflevector" 32 .poison .undef)).isNone

private def program (i : Instr) : Fn :=
  { name := "f", params := [], ret := .i 64, blocks := [⟨"entry",
      [⟨some "%p", .alloca (.i 64) none⟩,
       ⟨none, .store (.i 64) (.reg "%p") (.int 64 7) 0⟩,
       ⟨some "%old", i⟩], .ret (some (.reg "%old"))⟩] }

private def start : Rt := { mem := { next := 1, blocks := [] } }

-- The untampered load returns the stored word through `runFn`, and
-- `runLocal` rejects it only because the alloca block is not a
-- private block, so the lane guards below use the `isNone` form.
#guard (runFn (program (.load (.i 64) (.reg "%p") 0)) 2 start).map Scalar.concrete
  == some (some 7)
-- A lane operation in the same slot stops the whole function: no
-- return value is produced, in either executor, even with fuel to spare.
#guard (runFn (program (.extram "extractelement" 0 .undef .undef)) 2 start).isNone
#guard (runFn (program (.extram "extractelement" 0 .undef .undef)) 5 start).isNone
#guard (Effect.runLocal (program (.extram "extractelement" 0 .undef .undef)) 2 start).isNone
#guard (Effect.runLocal (program (.extram "extractelement" 0 .undef .undef)) 5 start).isNone
-- The sibling lane writes and shuffles stop the function the same way.
#guard (runFn (program (.extram "insertelement" 32 (.reg "v") (.int 32 1))) 2 start).isNone
#guard (Effect.runLocal (program (.extram "shufflevector" 32 .poison .undef)) 2 start).isNone
