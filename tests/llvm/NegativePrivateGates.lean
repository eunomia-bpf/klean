import Solver.Llvm.Effect

/-! Negative soundness tests for the private-path gates (`Effect.internal`,
`Effect.privatePtr`, `Effect.localCall`, `Effect.localTerm`,
`Effect.runInternal`, `Effect.runLocal`) and for `finish` on the
terminators the local executor must not invent a successor for. The other
negative suites pin individual gates (`internalBody` in
`NegativeLoopSearch`, `extram` rejection in `NegativeFence`); these pin
the gates themselves, on both sides, so a gate that admits everything
(shared loads, unknown calls, non-private blocks, `callbr`/`unreachable`
terminators) or rejects everything fails this file. -/

open Klean.Llvm Klean.Llvm.Effect

-- A state whose only private block is block 1, with registers naming a
-- private pointer (`p`, block 1), a shared pointer (`q`, block 2), and
-- a block-0 pointer (`z`).
private def state : Rt :=
  { mem := Mem.empty, privateBlocks := [1],
    regs := [("p", .word (ptrOf 1 0)), ("q", .word (ptrOf 2 0)),
             ("z", .word (ptrOf 0 0))] }

-- `privatePtr` reads the block tag only: block 1 is private, blocks 2
-- and 0 are not, and a missing register has no pointer at all.
example : privatePtr state (.reg "p") = true := by decide
example : privatePtr state (.reg "q") = false := by decide
example : privatePtr state (.reg "z") = false := by decide
example : privatePtr state (.reg "missing") = false := by decide
-- A 64-bit literal masks to block 0, so no literal names a private block:
-- only a register holding a tagged pointer does.
example : privatePtr state (.int 64 1) = false := by decide

-- Integer loads and stores are internal only through a private pointer.
-- A shared pointer, a non-integer access, and a poison operand are all
-- external, even though the scalar evaluator could compute them.
example : internal state (.load (.i 32) (.reg "p") 4) = true := by decide
example : internal state (.store (.i 32) (.reg "p") (.int 32 1) 4) = true := by decide
example : internal state (.load (.i 32) (.reg "q") 4) = false := by decide
example : internal state (.store (.i 32) (.reg "q") (.int 32 1) 4) = false := by decide
example : internal state (.load (.ptr) (.reg "p") 4) = false := by decide
example : internal state (.load (.i 32) .poison 4) = false := by decide

-- Every other non-call instruction is internal, including an `extram`
-- statement: `runInternal` still refuses it because `applyInstr` does.
example : internal state (.binop .add {} 32 (.reg "p") (.int 32 1)) = true := by decide
example : internal state (.extram "fence" 0 .undef .undef) = true := by decide

-- A call is internal only when it is a scalar intrinsic or a lifetime
-- marker carrying its pointer. An external function, an indirect call,
-- an assembly call, and a marker without arguments are external.
example : localCall ⟨.fn "llvm.cttz.i32", [(.reg "p")], some (.i 32), false⟩ = true := by decide
example : localCall ⟨.fn "llvm.lifetime.start.p0", [(.reg "p")], none, false⟩ = true := by decide
example : localCall ⟨.fn "llvm.lifetime.end.p0", [(.reg "p")], none, false⟩ = true := by decide
example : localCall ⟨.fn "external", [(.reg "p")], some (.i 32), false⟩ = false := by decide
example : localCall ⟨.fn "llvm.lifetime.start.p0", [], none, false⟩ = false := by decide
example : localCall ⟨.indirect (.reg "p"), [], some (.i 32), false⟩ = false := by decide
example : localCall ⟨.asm "nop" false, [], some (.i 32), false⟩ = false := by decide
example : internal state (.call ⟨.fn "llvm.abs.i32", [(.reg "p")], some (.i 32), false⟩) = true := by decide
example : internal state (.call ⟨.fn "external", [], some (.i 32), false⟩) = false := by decide

-- Only `callbr` suspends a block; every other terminator is local.
example : localTerm (.br "next") = true := by decide
example : localTerm (.cbr (.reg "p") "a" "b") = true := by decide
example : localTerm (.ret (some (.reg "p"))) = true := by decide
example : localTerm (.unreachable) = true := by decide
example : localTerm (.callbr ⟨.asm "nop" false, [], none, false⟩ "entry" []) = false := by decide

-- `runInternal` replays a private prefix and stops at the first
-- external instruction, at the first scalar failure, and at the first
-- unmodelled instruction. Dropping `privateBlocks` turns the private
-- load external, so the same body is rejected.
private def prefixBody : List Stmt := [
  ⟨some "a", .binop .add {} 32 (.int 32 1) (.int 32 2)⟩,
  ⟨none, .store (.i 32) (.reg "p") (.reg "a") 4⟩]

private def allocated : Rt := { state with mem := (Mem.empty.alloc 8).1 }

example : (runInternal allocated prefixBody).isSome = true := by decide
example : (runInternal { allocated with privateBlocks := [] } prefixBody).isNone = true := by decide
example : (runInternal state [⟨none, .load (.i 32) (.reg "q") 4⟩]).isNone = true := by decide
example : (runInternal state
    [⟨none, .binop .udiv {} 32 (.int 32 1) (.int 32 0)⟩]).isNone = true := by decide
example : (runInternal state [⟨none, .extram "fence" 0 .undef .undef⟩]).isNone = true := by decide

-- `runLocal` runs a whole private function and rejects the tampered
-- forms: a shared load, an external call, a `callbr` terminator, a
-- missing entry block, and zero fuel all produce no return value.
private def program (body : List Stmt) (term : Term) : Fn :=
  { name := "f", params := [], ret := .i 32, blocks := [⟨"entry", body, term⟩] }

example : runLocal (program [⟨some "a", .binop .add {} 32 (.int 32 1) (.int 32 2)⟩]
    (.ret (some (.reg "a")))) 2 state = some (.word 3) := by decide
example : runLocal (program [⟨none, .load (.i 32) (.reg "q") 4⟩]
    (.ret (some (.reg "q")))) 2 state = none := by decide
example : runLocal (program [⟨some "v", .call ⟨.fn "external", [], some (.i 32), false⟩⟩]
    (.ret (some (.reg "v")))) 2 state = none := by decide
example : runLocal (program [] (.callbr ⟨.asm "nop" false, [], none, false⟩ "entry" []))
    2 state = none := by decide
private def missingEntry : Fn :=
  { name := "f", params := [], ret := .i 32,
    blocks := [⟨"other", [], .ret (some (.int 32 1))⟩] }

example : runLocal missingEntry 2 state = none := by decide
example : runLocal (program [⟨some "a", .binop .add {} 32 (.int 32 1) (.int 32 2)⟩]
    (.ret (some (.reg "a")))) 0 state = none := by decide

-- `finish` gives `callbr` and `unreachable` no successor and no
-- result: neither may fall through to a default. A void `ret` still
-- returns word 0, so the rejections are attributable to the terminator.
example : finish state .void (.callbr ⟨.asm "nop" false, [], none, false⟩ "entry" []) = none := by decide
example : finish state .void .unreachable = none := by decide
example : finish state .void (.ret none) = some (.done (.word 0)) := by rfl
example : finish state (.i 32) (.br "next") = some (.jump "next") := by rfl
