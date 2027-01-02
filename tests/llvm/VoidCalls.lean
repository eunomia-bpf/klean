import Solver.Llvm.Semantics

/-!
A void call continues only when it cannot write memory. A callee body, inline
assembly and an indirect target are all unknown to the word evaluator, so a
later load must not see the earlier bytes.
-/

open Klean.Llvm

private def state : Rt :=
  { mem := Mem.empty
    regs := [("t", .word 1), ("f", .word 0), ("bad", .poison), ("p", .word 0)] }

private def steps (callee : Callee) (args : List Val := []) : Bool :=
  (applyInstr state none (.call { callee, args, ret := none })).isSome

-- Unknown effects.
example : steps (.fn "update") [.reg "p"] = false := by decide +kernel
example : steps (.fn "update") = false := by decide +kernel
example : steps (.asm "incl (%0)" true) [.reg "p"] = false := by decide +kernel
example : steps (.indirect (.reg "p")) = false := by decide +kernel
example : steps (.fn "llvm.trap") = false := by decide +kernel
-- An unmodeled intrinsic with a poison operand.
example : steps (.fn "llvm.x86.sse2.clflush") [.reg "bad"] = false := by decide +kernel

-- Debug and alias scope intrinsics have no memory effect.
example : steps (.fn "llvm.dbg.value") = true := by decide +kernel
example : steps (.fn "llvm.experimental.noalias.scope.decl") = true := by decide +kernel
example : steps (.fn "llvm.va_end.p0") [.reg "p"] = true := by decide +kernel

-- A false or poisoned assumption is undefined behavior.
example : steps (.fn "llvm.assume") [.reg "t"] = true := by decide +kernel
example : steps (.fn "llvm.assume") [.reg "f"] = false := by decide +kernel
example : steps (.fn "llvm.assume") [.reg "bad"] = false := by decide +kernel
example : steps (.fn "llvm.assume") = false := by decide +kernel

/-- Store a byte, make a void call, then return the byte. -/
private def caller (callee : Callee) : Fn :=
  { name := "caller", params := [], ret := .i 8
    blocks := [{ label := "entry"
                 body := [
                   { result := some "slot", body := .alloca (.i 8) none },
                   { result := none, body := .store (.i 8) (.reg "slot") (.int 8 7) 1 },
                   { result := none, body := .call { callee, args := [], ret := none } },
                   { result := some "v", body := .load (.i 8) (.reg "slot") 1 }]
                 term := .ret (some (.reg "v")) }] }

example : runEntry (caller (.fn "update")) 1 [] = none := by decide +kernel
example : runEntry (caller (.asm "" true)) 1 [] = none := by decide +kernel
example : runEntry (caller (.fn "llvm.dbg.value")) 1 [] = some 7 := by decide +kernel
