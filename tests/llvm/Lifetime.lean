import Solver.Llvm.Lifetime
import Solver.EndToEnd.ReadOnly
import Solver.EndToEnd.StepBound
import Solver.Certificate.LoopBound
import Solver.Llvm.Symbolic.Closed

/-!
A lifetime marker keeps registers and other objects, and leaves the marked
object unreadable until it is written again. Write exclusion and step bounds
pass across it.
-/
namespace Klean.Tests.LlvmLifetime
open Klean.Llvm Solver.EndToEnd

def marker (name : String) (args : List Val) : Stmt :=
  ⟨none, .call ⟨.fn name, args, none, false⟩⟩

/-- Store into two objects, mark the first, then run `tail`. -/
def marked (intrinsic : String) (args : List Val) (tail : List Stmt) : Fn :=
  { name := "marked", params := [], ret := .i 64, blocks := [
      ⟨"entry", [⟨some "a", .alloca (.i 64) none⟩,
                 ⟨some "b", .alloca (.i 64) none⟩,
                 ⟨none, .store (.i 64) (.reg "a") (.int 64 7) 8⟩,
                 ⟨none, .store (.i 64) (.reg "b") (.int 64 9) 8⟩,
                 marker intrinsic args] ++ tail, .ret (some (.reg "v"))⟩] }

def loadA : List Stmt := [⟨some "v", .load (.i 64) (.reg "a") 8⟩]
def loadB : List Stmt := [⟨some "v", .load (.i 64) (.reg "b") 8⟩]
def rewriteA : List Stmt := ⟨none, .store (.i 64) (.reg "a") (.int 64 3) 8⟩ :: loadA

#guard runEntry (marked "llvm.lifetime.start.p0" [.reg "a"] loadA) 1 [] = none
#guard runEntry (marked "llvm.lifetime.end.p0" [.reg "a"] loadA) 1 [] = none
-- Extraction records a return type for the void marker.
#guard runEntry { name := "extracted", params := [], ret := .i 64, blocks := [
    ⟨"entry", [⟨some "a", .alloca (.i 64) none⟩,
               ⟨none, .store (.i 64) (.reg "a") (.int 64 7) 8⟩,
               ⟨none, .call ⟨.fn "llvm.lifetime.end.p0", [.int 64 8, .reg "a"], some (.i 64), false⟩⟩,
               ⟨some "v", .load (.i 64) (.reg "a") 8⟩], .ret (some (.reg "v"))⟩] } 1 [] = none
-- The older form passes the size first.
#guard runEntry (marked "llvm.lifetime.end.p0" [.int 64 8, .reg "a"] loadA) 1 [] = none
#guard runEntry (marked "llvm.lifetime.end.p0" [.reg "a"] loadB) 1 [] = some 9
#guard runEntry (marked "llvm.lifetime.start.p0" [.reg "a"] rewriteA) 1 [] = some 3
#guard runEntry (marked "llvm.lifetime.start.p0" [.poison] loadB) 1 [] = none

/-- A marker between two instructions of a function with no memory writes. -/
def quiet : Fn :=
  { name := "quiet", params := [("p", .ptr)], ret := .void, blocks := [
      ⟨"entry", [marker "llvm.lifetime.start.p0" [.reg "p"],
                 ⟨some "v", .load (.i 64) (.reg "p") 8⟩,
                 marker "llvm.lifetime.end.p0" [.reg "p"]], .ret none⟩] }

example : Solver.EndToEnd.ReadOnly.checkReturning quiet = true := by decide +kernel
example : Solver.EndToEnd.StepBound.check quiet [] 4 = true := by decide +kernel
-- Other intrinsics stay effects of the caller.
example : Solver.EndToEnd.SSA.external ⟨.fn "llvm.memset.p0.i64", [], none, false⟩ = false := by decide +kernel

-- The leaf bound counts a marker as one local step.
#guard Solver.Certificate.LoopBound.bound (marked "llvm.lifetime.end.p0" [.reg "a"] loadB) 4 = some 7
example : Solver.Certificate.LoopBound.Verified
    (marked "llvm.lifetime.end.p0" [.reg "a"] loadB) 7 :=
  Solver.Certificate.LoopBound.verified (fuel := 4) (by decide +kernel)

/-- Closure selection passes a marker on a pointer which nothing reads. -/
def passes (ptr : Val) : Fn :=
  { name := "passes", params := [("p", .ptr), ("x", .i 64)], ret := .i 64, blocks := [
      ⟨"entry", [⟨none, .call ⟨.fn "llvm.lifetime.start.p0", [ptr], some (.i 64), false⟩⟩,
                 marker "llvm.lifetime.end.p0" [ptr]], .ret (some (.reg "x"))⟩] }

open Klean.Llvm.Symbolic in
example : (Closed.select [passes (.reg "p")]).map (·.name) = ["passes"] := by decide +kernel
-- A pointer with no known value stays open.
open Klean.Llvm.Symbolic in
example : (Closed.select [passes (.reg "q")]).map (·.name) = [] := by decide +kernel

end Klean.Tests.LlvmLifetime
