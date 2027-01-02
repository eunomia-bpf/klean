import Solver.Certificate.InductiveBound

open Klean.Llvm Solver.Certificate

-- One entry visit followed by at most two visits on the back edge.
-- The guard refines q to [1,25] there and to zero on exit.
private def digits (divisor : Int) : Fn :=
  { name := "digits", params := [("input", .i 64)], ret := .i 8, blocks := [
    ⟨"entry", [⟨some "seed", .trunc 64 8 (.reg "input")⟩], .br "loop"⟩,
    ⟨"loop", [
      ⟨some "i", .phi (.i 8) [(.reg "seed", "entry"), (.reg "q", "loop")]⟩,
      ⟨some "q", .binop .udiv {} 8 (.reg "i") (.int 8 divisor)⟩,
      ⟨some "again", .icmp .ne 8 (.reg "q") (.int 8 0)⟩],
      .cbr (.reg "again") "loop" "exit"⟩,
    ⟨"exit", [], .ret (some (.reg "q"))⟩] }

private def rows (dest split : Nat) : InductiveBound.Table := #[
  ⟨⟨"", "entry", [("input", none)]⟩, 15, 1, 0, none⟩,
  ⟨⟨"entry", "loop", [("seed", some ⟨0, 255⟩)]⟩, 13, dest, 3, none⟩,
  ⟨⟨"loop", "loop", [("q", some ⟨1, 25⟩)]⟩, 9, 2, 3, some ("q", [split])⟩,
  ⟨⟨"loop", "exit", [("q", some ⟨0, 0⟩)]⟩, 1, 0, 0, none⟩]

example : LoopBound.Verified (digits 10) 15 :=
  InductiveBound.verified (rows := rows 2 3) (by decide +kernel)

-- Wrong predecessor, missing row, uncovered band, insufficient budget,
-- and a recurrence with no strict drop all fail independently.
example : InductiveBound.check (digits 10) (rows 1 3) 15 = false := by decide +kernel
example : InductiveBound.check (digits 10) (rows 4 3) 15 = false := by decide +kernel
example : InductiveBound.check (digits 10) (rows 2 2) 15 = false := by decide +kernel
example : InductiveBound.check (digits 10) (rows 2 3) 14 = false := by decide +kernel
example : InductiveBound.check (digits 1) (rows 2 3) 15 = false := by decide +kernel

-- Older unordered certificates can offer more than one invariant per edge.
example : Reduced.edge #[⟨"z", "l", []⟩, ⟨"a", "l", [("missing", none)]⟩,
    ⟨"a", "l", []⟩] "a" "l" [] = true := by decide +kernel

open InductiveBound.Linear

-- Pay the first traversal separately. Rows 3 and 5 then carry the
-- concrete rank through the header phi and the guarded latch.
private def counter (op : BinOp) (fl : Flags) (step : Int) (q : IcmpPred)
    (limit : Int) (back : String := "next") (cond : String := "again") : Fn :=
  { name := "counter", params := [], ret := .i 8, blocks := [
    ⟨"entry", [], .br "head"⟩,
    ⟨"head", [⟨some "i", .phi (.i 8) [(.int 8 8, "entry"), (.reg back, "body")]⟩], .br "body"⟩,
    ⟨"body", [
      ⟨some "next", .binop op fl 8 (.reg "i") (.int 8 step)⟩,
      ⟨some "again", .icmp q 8 (.reg "next") (.int 8 limit)⟩],
      .cbr (.reg cond) "head" "exit"⟩,
    ⟨"exit", [], .ret (some (.reg "next"))⟩] }

private def plan (k : Nat) : Plan := #[
  ⟨"", "entry", 1292, 0, "", 0, 0, 0, 1, 0, none⟩,
  ⟨"entry", "head", 1291, 0, "", 0, 0, 0, 2, 0, none⟩,
  ⟨"head", "body", 1289, 0, "", 0, 0, 0, 3, 4, none⟩,
  ⟨"body", "head", 6, 5, "next", 8, k, 0, 5, 0, none⟩,
  ⟨"body", "exit", 1, 0, "", 0, 0, 0, 0, 0, none⟩,
  ⟨"head", "body", 4, 5, "i", 8, k, 0, 3, 4, none⟩]

example : LoopBound.Verified (counter .add {nuw := true} 1 .ult 20) 1292 :=
  verified (a := plan 0) (by decide +kernel)
example : LoopBound.Verified (counter .sub {} 1 .ne 0) 1292 :=
  verified (a := plan 1) (by decide +kernel)
example : LoopBound.Verified (counter .add {} (-4) .ugt 3) 1292 :=
  verified (a := plan 4) (by decide +kernel)

-- Even steps cannot hit an odd target. A missing guard, a stale phi
-- input, a zero increment and a short stride guard each invalidate replay.
example : check (counter .add {} 2 .ne 9) (plan 0) 1292 = false := by decide +kernel
example : check (counter .sub {} 1 .ne 0 "next" "i") (plan 1) 1292 = false := by decide +kernel
example : check (counter .sub {} 1 .ne 0 "i") (plan 1) 1292 = false := by decide +kernel
example : check (counter .add {nuw := true} 0 .ult 20) (plan 0) 1292 = false := by decide +kernel
example : check (counter .sub {} 4 .ugt 2) (plan 4) 1292 = false := by decide +kernel
example : check (counter .sub {} 1 .ne 0) (plan 1) 1291 = false := by decide +kernel

example : LoopBound.Verified (counter .sub {} 4 .sgt 3) 1292 :=
  verified (a := plan 4) (by decide +kernel)
example : check (counter .sub {} 4 .sge 3) (plan 4) 1292 = false := by decide +kernel

-- The inner axis is reset on every outer trip. Repeating either old
-- counter instead would make a reachable cycle with no progress.
private def nested (outer inner : String) : Fn :=
  { name := "nested", params := [], ret := .void, blocks := [
    ⟨"entry", [], .br "outer"⟩,
    ⟨"outer", [⟨some "i", .phi (.i 8) [(.int 8 0, "entry"), (.reg outer, "latch")]⟩], .br "inner"⟩,
    ⟨"inner", [
      ⟨some "j", .phi (.i 8) [(.int 8 4, "outer"), (.reg inner, "inner")]⟩,
      ⟨some "dec", .binop .sub {} 8 (.reg "j") (.int 8 1)⟩,
      ⟨some "again", .icmp .ne 8 (.reg "dec") (.int 8 0)⟩],
      .cbr (.reg "again") "inner" "latch"⟩,
    ⟨"latch", [
      ⟨some "inc", .binop .add {nuw := true} 8 (.reg "i") (.int 8 1)⟩,
      ⟨some "more", .icmp .ult 8 (.reg "inc") (.int 8 8)⟩],
      .cbr (.reg "more") "outer" "exit"⟩,
    ⟨"exit", [], .ret none⟩] }

private def pairPlan (scale : Nat) : Plan := #[
  ⟨"", "entry", 267548, 0, "", 0, 0, 0, 1, 0, none⟩,
  ⟨"entry", "outer", 267547, 0, "", 0, 0, 0, 2, 0, none⟩,
  ⟨"outer", "inner", 267545, 0, "", 0, 0, 0, 3, 4, none⟩,
  ⟨"inner", "inner", 266517, 4, "dec", 8, 1, 1, 3, 4, none⟩,
  ⟨"inner", "latch", 266513, 0, "", 0, 0, 0, 5, 6, none⟩,
  ⟨"latch", "outer", 1038, 0, "", 0, 0, 0, 7, 0, some ⟨scale, "inc", 8, 0, 0⟩⟩,
  ⟨"latch", "exit", 1, 0, "", 0, 0, 0, 0, 0, none⟩,
  ⟨"outer", "inner", 1036, 0, "", 0, 0, 0, 8, 9, some ⟨scale, "i", 8, 0, 0⟩⟩,
  ⟨"inner", "inner", 8, 4, "dec", 8, 1, 1, 8, 9, some ⟨scale, "i", 8, 0, 0⟩⟩,
  ⟨"inner", "latch", 4, 0, "", 0, 0, 0, 5, 6, some ⟨scale, "i", 8, 0, 0⟩⟩]

example : LoopBound.Verified (nested "inc" "dec") 267548 :=
  verified (a := pairPlan 1037) (by decide +kernel)
example : check (nested "i" "dec") (pairPlan 1037) 267548 = false := by decide +kernel
example : check (nested "inc" "j") (pairPlan 1037) 267548 = false := by decide +kernel
example : check (nested "inc" "dec") (pairPlan 1036) 267548 = false := by decide +kernel

private def single (ty : Ty) (first second : Stmt) (guard : Instr) : Fn :=
  { name := "single", params := [("p", ty), ("n", .i 64)], ret := .void, blocks := [
    ⟨"entry", [], .br "loop"⟩,
    ⟨"loop", [⟨some "x", .phi ty [(.reg "p", "entry"), (.reg "next", "loop")]⟩,
      first, second, ⟨some "more", guard⟩], .cbr (.reg "more") "loop" "exit"⟩,
    ⟨"exit", [], .ret none⟩] }

private def limit : Nat := 5 * 2^64 + 12
private def one (k : Nat) : Plan := #[
  ⟨"", "entry", limit, 0, "", 0, 0, 0, 1, 0, none⟩,
  ⟨"entry", "loop", limit-1, 0, "", 0, 0, 0, 2, 3, none⟩,
  ⟨"loop", "loop", 6, 5, "next", 64, k, 1, 2, 3, none⟩,
  ⟨"loop", "exit", 1, 0, "", 0, 0, 0, 0, 0, none⟩]

private def walk (stride : Int) (src : String) (stop : Val) :=
  single .ptr ⟨some "next", .gep (.i 8) (.reg "x") [⟨.i 64, .int 64 stride⟩]⟩
    ⟨some "off", .zext 64 64 (.reg src) false⟩ (.icmp .ult 64 (.reg "off") stop)

example : LoopBound.Verified (walk 1 "x" (.reg "n")) limit :=
  verified (a := one 0) (by decide +kernel)
example : LoopBound.Verified (walk 4 "x" (.int 64 1024)) limit :=
  verified (a := one 0) (by decide +kernel)
-- A different address or a stride that could wrap invalidates the proof.
example : check (walk 1 "p" (.reg "n")) (one 0) limit = false := by decide +kernel
example : check (walk 2 "x" (.int 64 (-1))) (one 0) limit = false := by decide +kernel

private def clearBit (src : String) :=
  single (.i 64) ⟨some "dec", .binop .add {} 64 (.reg "x") (.int 64 (-1))⟩
    ⟨some "next", .binop .and {} 64 (.reg src) (.reg "x")⟩
    (.icmp .ne 64 (.reg "next") (.int 64 0))

example : LoopBound.Verified (clearBit "dec") limit :=
  verified (a := one 1) (by decide +kernel)
example : check (clearBit "x") (one 1) limit = false := by decide +kernel

private def withCall (callee : Callee) (dst : String) :=
  single (.i 64) ⟨some "next", .binop .lshr {} 64 (.reg "x") (.int 64 1)⟩
    ⟨some dst, .call ⟨callee, [], some (.i 64), false⟩⟩
    (.icmp .ne 64 (.reg "next") (.int 64 0))

example : LoopBound.Responding (withCall (.fn "f") "v") limit :=
  responding_sound (a := one 1) (by decide +kernel)
example : check (withCall (.fn "f") "v") (one 1) limit = false := by decide +kernel
example : responding (withCall (.fn "f") "next") (one 1) limit = false := by decide +kernel
example : responding (withCall (.indirect (.reg "f")) "v") (one 1) limit = false := by decide +kernel
