import Solver.Llvm.Semantics
import Solver.Llvm.Effect

/-! Void calls in the word evaluator and the effect machine. -/

open Klean.Llvm

private def step (callee : Callee) (args : List Val) : Option Rt :=
  applyInstr { mem := Mem.empty, callRet := fun _ _ => some 0, asmRet := fun _ _ => some 0 }
    none (.call { callee, args, ret := none })

#guard (step (.fn "external") []).isNone
#guard (step (.asm "" true) []).isSome
#guard (step (.indirect (.reg "p")) []).isNone
#guard (step (.fn "llvm.assume") [.int 1 1]).isSome
#guard (step (.fn "llvm.assume") [.int 1 0]).isNone
#guard (step (.fn "llvm.assume") [.poison]).isNone
#guard (step (.fn "llvm.dbg.value") [.undef]).isSome
#guard (step (.fn "llvm.va_end.p0") [.undef]).isSome
#guard (step (.fn "llvm.experimental.noalias.scope.decl") [.undef]).isSome

private def unknown : Fn :=
  { name := "f", params := [], ret := .void,
    blocks := [{ label := "entry",
                 body := [{ result := none,
                            body := .call { callee := .fn "external", args := [], ret := none } }],
                 term := .ret none }] }

private def start : Effect.Frame := ⟨unknown, unknown.blocks.head!, { mem := Mem.empty }⟩

-- The effect machine suspends on the callee and resumes on a unit response only.
#guard match Effect.next (fun _ _ _ => none) start with
  | .vis (.call "external") k =>
    (match k .unit with | .running _ => true | _ => false) &&
      (match k (.word 0) with | .faulted _ => true | _ => false)
  | _ => false
