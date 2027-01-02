import Solver.Certificate.LoopBound

/-! Negative soundness tests for the cyclic step-bound search
(`LoopBound.bound` / `checkCycles`) and the body-classification gates it
stands on (`Cutpoint.internalBody` / `directBody`), which the other
negative suites do not pin: the inductive-bound suites tamper plans for
`InductiveBound.check`, but the worklist search that issues a peak for
a loop it can unroll exactly, the component levels that keep a cycle
from hiding an external call, and the call-shape gate that decides
whether a body may be bounded at all are exercised here. Each rejection
is paired with the untampered function or level assignment that the
checker accepts, so a checker that rejected everything would fail the
suite. -/

open Klean.Llvm Solver.Certificate Solver.Certificate.LoopBound

-- A counting loop whose header phi is fed by a constant on the entry
-- edge, so the worklist resolves the guard exactly and terminates.
-- `bound` issues the peak cost `some 52` once the fuel covers the
-- unrolled visits, and `none` below the exact fuel threshold.
private def countLoop (step : Int) (guard : IcmpPred) (lim : Int) : Fn :=
  { name := "count", params := [], ret := .i 8, blocks := [
    ⟨"entry", [], .br "head"⟩,
    ⟨"head", [⟨some "i", .phi (.i 8) [(.int 8 0, "entry"), (.reg "next", "body")]⟩],
      .br "body"⟩,
    ⟨"body", [⟨some "next", .binop .add {} 8 (.reg "i") (.int 8 step)⟩,
              ⟨some "again", .icmp guard 8 (.reg "next") (.int 8 lim)⟩],
      .cbr (.reg "again") "head" "exit"⟩,
    ⟨"exit", [], .ret (some (.reg "next"))⟩] }

example : LoopBound.bound (countLoop 1 .ult 10) 22 = some 52 := by decide +kernel
example : LoopBound.bound (countLoop 1 .ult 10) 30 = some 52 := by decide +kernel
-- One visit of fuel short, the worklist exhausts before the exit visit
-- is priced, so no bound is issued at all.
example : LoopBound.bound (countLoop 1 .ult 10) 21 = none := by decide +kernel
example : LoopBound.bound (countLoop 1 .ult 10) 0 = none := by decide +kernel

-- A zero step never leaves the guard true, so the worklist never
-- reaches the exit and no fuel suffices. A signed guard that is
-- already false on the first visit prices only the entry path.
example : LoopBound.bound (countLoop 0 .ult 10) 30 = none := by decide +kernel
example : LoopBound.bound (countLoop 1 .ne 0) 30 = none := by decide +kernel
example : LoopBound.bound (countLoop 1 .sgt 10) 4 = some 7 := by decide +kernel
example : LoopBound.bound (countLoop 1 .sgt 10) 3 = none := by decide +kernel

-- Tampering the recurrence or the guard limit changes the peak the
-- checker issues: the honest `some 52` is not a sound claim about
-- either tampered loop, and one extra iteration of limit exhausts the
-- fuel that was exact for the honest loop.
example : LoopBound.bound (countLoop 2 .ult 10) 22 = some 27 := by decide +kernel
example : LoopBound.bound (countLoop 2 .ult 10) 22 ≠ some 52 := by decide +kernel
example : LoopBound.bound (countLoop 1 .ult 9) 20 = some 47 := by decide +kernel
example : LoopBound.bound (countLoop 1 .ult 9) 20 ≠ some 52 := by decide +kernel
example : LoopBound.bound (countLoop 1 .ult 11) 22 = none := by decide +kernel
example : LoopBound.bound (countLoop 1 .ult 11) 40 = some 57 := by decide +kernel

-- Component levels must not increase along an edge, and an edge whose
-- target rises is rejected even when every other level is honest.
-- The all-default assignment is accepted: it is vacuous, not a
-- certificate that the cycle is internal, which is why `checkCycles`
-- is paired with `internalBody` below.
example : checkCycles (countLoop 1 .ult 10)
    [("entry", 2), ("head", 1), ("body", 1), ("exit", 0)] = true := by decide +kernel
example : checkCycles (countLoop 1 .ult 10) [] = true := by decide +kernel
example : checkCycles (countLoop 1 .ult 10)
    [("entry", 2), ("head", 2), ("body", 1), ("exit", 0)] = false := by decide +kernel
example : checkCycles (countLoop 1 .ult 10)
    [("entry", 2), ("head", 1), ("body", 2), ("exit", 0)] = false := by decide +kernel
example : checkCycles (countLoop 1 .ult 10)
    [("entry", 2), ("head", 1), ("body", 1), ("exit", 3)] = false := by decide +kernel
-- Omitting the header drops it to the default level 0, below its
-- predecessor's, so the entry edge is rejected.
example : checkCycles (countLoop 1 .ult 10)
    [("entry", 2), ("body", 1), ("exit", 0)] = false := by decide +kernel

-- A `switch` successor with no outgoing edges is unconstrained from
-- above: raising only a leaf's level keeps the assignment sound. The
-- rejection is raising a successor *above its predecessor*, which
-- breaks the entry edge.
private def switchFn : Fn := { name := "sw", params := [], ret := .i 8, blocks := [
  ⟨"entry", [], .switch (.int 8 1) "exit" [⟨1, "one"⟩, ⟨2, "two"⟩]⟩,
  ⟨"one", [], .ret (some (.int 8 1))⟩,
  ⟨"two", [], .ret (some (.int 8 2))⟩,
  ⟨"exit", [], .ret (some (.int 8 0))⟩] }

example : checkCycles switchFn
    [("entry", 2), ("one", 1), ("two", 1), ("exit", 0)] = true := by decide +kernel
example : checkCycles switchFn
    [("entry", 2), ("one", 1), ("two", 2), ("exit", 0)] = true := by decide +kernel
example : checkCycles switchFn
    [("entry", 1), ("one", 2), ("two", 1), ("exit", 0)] = false := by decide +kernel
example : checkCycles switchFn [] = true := by decide +kernel
example : LoopBound.bound switchFn 10 = some 2 := by decide +kernel
example : LoopBound.bound switchFn 1 = none := by decide +kernel

-- The body gate: only a scalar intrinsic or a lifetime marker with a
-- pointer argument runs in place. A plain function call, an inline
-- assembly call, an indirect call, or an `extram` statement suspends
-- for a response, so the search issues no bound for the body.
private def callFn (callee : Callee) (ret : Option Ty) (body : List Stmt) : Fn :=
  { name := "callFn", params := [], ret := .void, blocks := [
    ⟨"entry", body ++ [⟨some "v", .call ⟨callee, [], ret, false⟩⟩], .ret none⟩] }

example : Cutpoint.internalBody (callFn (.fn "llvm.cttz.i32") (some (.i 32)) []) = true :=
  by decide +kernel
example : Cutpoint.internalBody (callFn (.fn "llvm.abs.i32") (some (.i 32)) []) = true :=
  by decide +kernel
example : Cutpoint.internalBody (callFn (.fn "llvm.cttz.i32") none []) = true :=
  by decide +kernel
example : LoopBound.bound (callFn (.fn "llvm.cttz.i32") (some (.i 32)) []) 10 = some 2 :=
  by decide +kernel
example : Cutpoint.internalBody (callFn (.fn "external") none []) = false := by decide +kernel
example : LoopBound.bound (callFn (.fn "external") none []) 10 = none := by decide +kernel
example : Cutpoint.internalBody (callFn (.asm "nop" false) none []) = false := by decide +kernel
example : Cutpoint.internalBody (callFn (.indirect (.reg "f")) none []) = false := by decide +kernel

-- `directBody` admits a named function call (it resumes in the
-- returning-call machine) but not assembly, whose destination the
-- syntax does not fix.
example : directBody (callFn (.fn "external") none []) = true := by decide +kernel
example : directBody (callFn (.fn "llvm.cttz.i32") (some (.i 32)) []) = true := by decide +kernel
example : directBody (callFn (.asm "nop" false) none []) = false := by decide +kernel

-- A lifetime marker is local only when it carries the pointer it
-- marks: with no argument there is nothing to bind, and a name that
-- merely shares the `llvm.lifetime` prefix is not a marker.
private def lifeFn (callee : Callee) (args : List Val) : Fn :=
  { name := "life", params := [], ret := .void, blocks := [
    ⟨"entry", [⟨none, .call ⟨callee, args, none, false⟩⟩], .ret none⟩] }

example : Cutpoint.internalBody (lifeFn (.fn "llvm.lifetime.start.p0") [(.reg "p")]) = true :=
  by decide +kernel
example : Cutpoint.internalBody (lifeFn (.fn "llvm.lifetime.end.p0") [(.reg "p")]) = true :=
  by decide +kernel
example : Cutpoint.internalBody (lifeFn (.fn "llvm.lifetime.start.p0") []) = false :=
  by decide +kernel
example : Cutpoint.internalBody (lifeFn (.fn "llvm.lifetimex.p0") [(.reg "p")]) = false :=
  by decide +kernel
example : LoopBound.bound (lifeFn (.fn "llvm.lifetime.start.p0") [(.reg "p")]) 10 = some 2 :=
  by decide +kernel

-- An `extram` statement or a `callbr` terminator suspends the body:
-- neither is internal, neither is direct, and no fuel prices it.
private def extramFn : Fn := { name := "e", params := [], ret := .void, blocks := [
  ⟨"entry", [⟨some "v", .extram "read" 32 (.int 32 0) (.int 32 1)⟩], .ret none⟩] }

example : Cutpoint.internalBody extramFn = false := by decide +kernel
example : directBody extramFn = false := by decide +kernel
example : LoopBound.bound extramFn 10 = none := by decide +kernel

private def callbrFn : Fn := { name := "cb", params := [], ret := .void, blocks := [
  ⟨"entry", [], .callbr ⟨.asm "nop" false, [], none, false⟩ "entry" []⟩] }

example : Cutpoint.internalBody callbrFn = false := by decide +kernel
example : directBody callbrFn = false := by decide +kernel
example : LoopBound.bound callbrFn 10 = none := by decide +kernel
example : checkCycles callbrFn [] = false := by decide +kernel
