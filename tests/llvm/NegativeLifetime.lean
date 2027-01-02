import Solver.Llvm.Lifetime
import Solver.Flow.ReadOnly
import Solver.Flow.StepBound

/-! Negative soundness tests for `llvm.lifetime.start`/`end` markers that the
other suites do not pin: `tests/llvm/Lifetime.lean` is positive-only, and
`NegativeVoid.lean` covers a single `end` and a poison pointer. Here the
marker name, its pointer argument, and its result binding are each tampered:
a prefix look-alike or an unmodelled `llvm.lifetime.begin`, an indirect
marker, a missing or unbound pointer, a pointer computed from poison, or a
marker that names a result must not forget (or bind) anything, while the
untampered marker forgets exactly the named block. Each rejection is a
kernel computation paired with the untampered marker, so a checker that
rejected everything (or accepted everything) fails. -/

open Klean.Llvm Solver.EndToEnd

private def empty : Rt := { mem := Mem.empty }

private def marker (name : String) (args : List Val) : Stmt :=
  ⟨none, .call ⟨.fn name, args, none, false⟩⟩

/-- Store into two objects, mark the first, then run `tail`. -/
private def marked (intrinsic : String) (args : List Val) (tail : List Stmt) : Fn :=
  { name := "marked", params := [], ret := .i 64, blocks := [
      ⟨"entry", [⟨some "a", .alloca (.i 64) none⟩,
                 ⟨some "b", .alloca (.i 64) none⟩,
                 ⟨none, .store (.i 64) (.reg "a") (.int 64 7) 8⟩,
                 ⟨none, .store (.i 64) (.reg "b") (.int 64 9) 8⟩,
                 marker intrinsic args] ++ tail, .ret (some (.reg "v"))⟩] }

private def loadA : List Stmt := [⟨some "v", .load (.i 64) (.reg "a") 8⟩]
private def loadB : List Stmt := [⟨some "v", .load (.i 64) (.reg "b") 8⟩]
private def rewriteA : List Stmt :=
  ⟨none, .store (.i 64) (.reg "a") (.int 64 3) 8⟩ :: loadA

-- The untampered marker forgets only the named block: `a` is unreadable,
-- `b` still reads 9, and a rewrite makes `a` readable again.
#guard runEntry (marked "llvm.lifetime.start.p0" [.reg "a"] loadA) 1 [] = none
#guard runEntry (marked "llvm.lifetime.end.p0" [.reg "a"] loadA) 1 [] = none
#guard runEntry (marked "llvm.lifetime.end.p0" [.reg "a"] loadB) 1 [] = some 9
#guard runEntry (marked "llvm.lifetime.start.p0" [.reg "a"] rewriteA) 1 [] = some 3
-- The older size-first form names the same block through its last argument.
#guard runEntry (marked "llvm.lifetime.end.p0" [.int 64 8, .reg "a"] loadA) 1 [] = none

-- A marker whose pointer is a GEP of the named object forgets that object,
-- but a GEP whose base is poison has no pointer to forget.
#guard runEntry { name := "gepMarker", params := [], ret := .i 64, blocks := [
    ⟨"entry", [⟨some "a", .alloca (.i 64) none⟩,
               ⟨none, .store (.i 64) (.reg "a") (.int 64 7) 8⟩,
               ⟨some "q", .gep (.i 64) (.reg "a") [{ ty := .i 64, value := .int 64 0 }]⟩,
               ⟨none, .call ⟨.fn "llvm.lifetime.start.p0", [.reg "q"], none, false⟩⟩,
               ⟨some "v", .load (.i 64) (.reg "a") 8⟩], .ret (some (.reg "v"))⟩] } 1 [] = none
#guard runEntry { name := "gepPoison", params := [], ret := .i 64, blocks := [
    ⟨"entry", [⟨some "a", .alloca (.i 64) none⟩,
               ⟨none, .store (.i 64) (.reg "a") (.int 64 7) 8⟩,
               ⟨some "q", .gep (.i 64) .poison [{ ty := .i 64, value := .int 64 0 }]⟩,
               ⟨none, .call ⟨.fn "llvm.lifetime.start.p0", [.reg "q"], none, false⟩⟩,
               ⟨some "v", .load (.i 64) (.reg "a") 8⟩], .ret (some (.reg "v"))⟩] } 1 [] = none

-- A name that merely shares the prefix is not a marker. With a `callRet`
-- oracle that would answer any returning call, `llvm.lifetime.begin`
-- and `llvm.lifetimex` bind their result and leave the stored value
-- readable, while the real marker binds nothing and makes the same
-- load reject. The gate is a character prefix, not a component match:
-- `llvm.lifetime.startx` is still a marker.
private def oracle : Rt := { empty with callRet := fun _ _ => some 42 }

private def afterMarker (name : String) : Option Rt :=
  match applyInstr oracle (some "a") (.alloca (.i 64) none) with
  | some st => match applyInstr st none (.store (.i 64) (.reg "a") (.int 64 7) 8) with
    | some st' => applyInstr st' (some "r")
        (.call ⟨.fn name, [.reg "a"], some (.i 32), false⟩)
    | none => none
  | none => none

#guard (match afterMarker "llvm.lifetime.begin.p0" with
  | some st => st.get "r" == some (.word 42) &&
      (applyInstr st (some "v") (.load (.i 64) (.reg "a") 8)).isSome
  | none => false)
#guard (match afterMarker "llvm.lifetimex.p0" with
  | some st => st.get "r" == some (.word 42) &&
      (applyInstr st (some "v") (.load (.i 64) (.reg "a") 8)).isSome
  | none => false)
#guard (match afterMarker "llvm.lifetime.startx.p0" with
  | some st => st.get "r" == none &&
      (applyInstr st (some "v") (.load (.i 64) (.reg "a") 8)).isNone
  | none => false)
#guard (match afterMarker "llvm.lifetime.start.p0" with
  | some st => st.get "r" == none &&
      (applyInstr st (some "v") (.load (.i 64) (.reg "a") 8)).isNone
  | none => false)
-- An indirect marker has no fixed name: it steps over nothing.
#guard runEntry { name := "indirect", params := [], ret := .i 64, blocks := [
    ⟨"entry", [⟨some "a", .alloca (.i 64) none⟩,
               ⟨none, .store (.i 64) (.reg "a") (.int 64 7) 8⟩,
               ⟨none, .call ⟨.indirect (.reg "a"), [.reg "a"], none, false⟩⟩,
               ⟨some "v", .load (.i 64) (.reg "a") 8⟩], .ret (some (.reg "v"))⟩] } 1 [] = none

-- With no pointer argument there is no block to forget, and an unbound
-- register or a poison pointer rejects instead of forgetting block 0.
#guard runEntry (marked "llvm.lifetime.start.p0" [] loadA) 1 [] = none
#guard runEntry (marked "llvm.lifetime.start.p0" [.reg "missing"] loadA) 1 [] = none
#guard runEntry (marked "llvm.lifetime.start.p0" [.poison] loadA) 1 [] = none
#guard runEntry (marked "llvm.lifetime.start.p0" [.int 64 8, .poison] loadA) 1 [] = none

-- A marker binds no result, even when the statement names one: the
-- previous binding survives, and a fresh name stays unbound. The
-- untampered marker still forgets the block.
#guard (match applyInstr { empty with regs := [("v", .word 5)] } (some "v")
    (.call ⟨.fn "llvm.lifetime.start.p0", [.int 64 0], none, false⟩) with
  | some st => st.get "v" == some (.word 5) | none => false)
#guard (match applyInstr empty (some "v")
    (.call ⟨.fn "llvm.lifetime.start.p0", [.int 64 0], none, false⟩) with
  | some st => st.get "v" == none | none => false)
-- A declared return type does not turn a marker into a value producer:
-- the block is still forgotten and the name stays unbound.
#guard (match applyInstr { empty with regs := [("v", .word 5)] } (some "v")
    (.call ⟨.fn "llvm.lifetime.end.p0", [.int 64 0], some (.i 1), false⟩) with
  | some st => st.get "v" == some (.word 5) | none => false)

-- `ReadOnly` mirrors the same name gate: a prefix look-alike is an
-- external effect that may write, so it is not read-only, while the
-- real marker between two loads keeps the function read-only.
private def quiet (intrinsic : String) : Fn :=
  { name := "quiet", params := [("p", .ptr)], ret := .void, blocks := [
      ⟨"entry", [marker intrinsic [.reg "p"],
                 ⟨some "v", .load (.i 64) (.reg "p") 8⟩,
                 marker "llvm.lifetime.end.p0" [.reg "p"]], .ret none⟩] }

example : Solver.EndToEnd.ReadOnly.checkReturning (quiet "llvm.lifetime.start.p0") = true := by
  decide +kernel
example : Solver.EndToEnd.StepBound.check (quiet "llvm.lifetime.start.p0") [] 4 = true := by
  decide +kernel
example : Solver.EndToEnd.ReadOnly.checkReturning (quiet "llvm.lifetime.begin.p0") = false := by
  decide +kernel
example : Solver.EndToEnd.ReadOnly.checkReturning (quiet "llvm.lifetimex.p0") = false := by
  decide +kernel
