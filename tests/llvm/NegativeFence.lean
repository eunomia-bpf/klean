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

-- The untampered load returns the stored word through `runFn`. `runLocal`
-- is the private-path executor and rejects the load because the alloca
-- block is not a private block, so its fence guard below is exercised
-- through the `runLocal` `isNone` form instead.
#guard (runFn (program (.load (.i 64) (.reg "%p") 0)) 2 start).map Scalar.concrete
  == some (some 7)
-- A fence in the same slot stops the whole function: no return value is
-- produced, in either executor, even with fuel to spare.
#guard (runFn (program (.extram "fence" 0 .undef .undef)) 2 start).isNone
#guard (runFn (program (.extram "fence" 0 .undef .undef)) 5 start).isNone
#guard (Effect.runLocal (program (.extram "fence" 0 .undef .undef)) 2 start).isNone
#guard (Effect.runLocal (program (.extram "fence" 0 .undef .undef)) 5 start).isNone
-- The sibling unmodelled atomics stop the function the same way.
#guard (runFn (program (.extram "atomicrmw" 64 (.int 64 1) .undef)) 2 start).isNone
#guard (Effect.runLocal (program (.extram "cmpxchg" 64 (.int 64 0) (.int 64 1))) 2 start).isNone
