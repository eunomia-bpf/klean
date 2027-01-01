import Solver.Llvm.Semantics

/-!
A void call continues only when it cannot write memory. A callee body,
inline assembly and an indirect target are all unknown to the word evaluator,
so a later load must not see the earlier bytes.
-/

open Klean.Llvm

private def state : Rt :=
  { mem := Mem.empty
    regs := [("t", .word 1), ("f", .word 0), ("bad", .poison), ("p", .word 0)] }

private def voidCall (callee : Callee) (args : List Val := []) : Instr :=
  .call { callee, args, ret := none }

private def steps (callee : Callee) (args : List Val := []) : Bool :=
  (applyInstr state none (voidCall callee args)).isSome

-- Unknown effects.
example : steps (.fn "update") [.reg "p"] = false := rfl
example : steps (.fn "update") = false := rfl
example : steps (.asm "incl (%0)" true) [.reg "p"] = false := rfl
example : steps (.indirect (.reg "p")) = false := rfl
example : steps (.fn "llvm.trap") = false := rfl
example : steps (.fn "llvm.x86.sse2.clflush") [.reg "p"] = false := rfl

-- Effect-free intrinsics.
example : steps (.fn "llvm.lifetime.start.p0") [.reg "p"] = true := rfl
example : steps (.fn "llvm.lifetime.end.p0") [.reg "p"] = true := rfl
example : steps (.fn "llvm.dbg.value") = true := rfl
example : steps (.fn "llvm.experimental.noalias.scope.decl") = true := rfl
example : steps (.fn "llvm.va_end.p0") [.reg "p"] = true := rfl

-- A false or poisoned assumption is undefined behavior.
example : steps (.fn "llvm.assume") [.reg "t"] = true := rfl
example : steps (.fn "llvm.assume") [.reg "f"] = false := rfl
example : steps (.fn "llvm.assume") [.reg "bad"] = false := rfl

-- A missing operand still fails for an effect-free intrinsic.
example : steps (.fn "llvm.lifetime.end.p0") [.reg "missing"] = false := rfl

-- The whole function no longer returns the byte the callee may have replaced.
private def caller (callee : String) : Fn :=
  { name := "caller", params := [], ret := .i 64
    blocks := [{ label := "entry"
                 body := [
                   { result := some "slot", body := .alloca (.i 64) none },
                   { result := none, body := .store (.i 64) (.reg "slot") (.int 64 7) 8 },
                   { result := none, body := voidCall (.fn callee) [.reg "slot"] },
                   { result := some "v", body := .load (.i 64) (.reg "slot") 8 }]
                 term := .ret (some (.reg "v")) }] }

example : runEntry (caller "update") 1 [] = none := rfl
example : runEntry (caller "llvm.lifetime.end.p0") 1 [] = some 7 := rfl
