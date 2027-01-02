import Solver.CallGraph.Budget
import Solver.Certificate.Cutpoint
import Solver.CallGraph.Memory

/-! A lifetime marker is a local step of the call graph machine: it needs no
callee binding and no dispatch site. -/
open Solver.CallGraph Klean.Llvm
open Klean.Llvm.Effect (Frame)

namespace CallGraphLifetime

private def call (name : String) : Stmt :=
  ⟨none, .call { callee := .fn name, args := [.reg "p"], ret := none }⟩

private def body (name : String) : Fn :=
  { name := "leaf", params := [("p", .ptr)], ret := .void,
    blocks := [⟨"entry", [call name, call "llvm.lifetime.end.p0"], .ret none⟩] }

private def graph : Graph := .leaf 0 ⟨10, 0, 0, [], [], []⟩

private def image (name : String) : ReadOnly.Image := .leaf 0 ⟨10, body name, []⟩
private def code (name : String) : Budget.Code := .leaf 0 ⟨⟨10, body name, []⟩, [], 3⟩

private def marked := "llvm.lifetime.start.p0"

example : ReadOnly.Verified (image marked) :=
  ReadOnly.verified (g := graph) (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : Budget.Verified (code marked) :=
  Budget.verified (g := graph) (by decide +kernel)

-- Other intrinsics still need a callee.
example : ReadOnly.checkPart graph (image "llvm.memset.p0.i64")
    (image "llvm.memset.p0.i64") = false := by decide +kernel
example : Budget.checkPart graph (code "llvm.memset.p0.i64")
    (code "llvm.memset.p0.i64") = false := by decide +kernel

private def memory (sources : Option (List String)) : Memory.Code :=
  .leaf 0 ⟨⟨10, body marked, []⟩, false, [], sources⟩

example : Memory.checkPart .order graph (memory none) (memory none) = true := by decide +kernel
example : Memory.checkPart .defined graph (memory none) (memory none) = true := by
  decide +kernel
-- A register source claim spans a marker, which binds no register.
example : Memory.checkPart .defined graph (memory (some ["p"])) (memory (some ["p"])) = true := by
  decide +kernel

-- The leaf step bound runs both markers itself.
example : Solver.Certificate.Cutpoint.Ranked (body marked) [] 3 :=
  Solver.Certificate.Cutpoint.ranked (by decide +kernel)
example : Solver.Certificate.Cutpoint.internalBody (body "llvm.memset.p0.i64") = false := by
  decide +kernel

private def hardware : Frame := ⟨body marked, ⟨"entry", [call marked], .ret none⟩, { mem := Mem.empty }⟩

-- A marker is a step of the frame, not a call awaiting a callee.
example : Effect.internal hardware.rt (call marked).body = true := by decide +kernel
example : Effect.internal hardware.rt (call "llvm.memset.p0.i64").body = false := by decide +kernel

end CallGraphLifetime
