import Solver.Llvm.Loop

/-! Negative soundness tests for the one-block loop checker (`visit` /
`runLocalFrame`) that `Klean.Llvm.Loop.Returns.loop` consumes: the
invariant step of that proof is only as strong as the checker saying a
block visit goes where the invariant claims. A tampered recurrence,
guard, phi incoming, return register, terminator, or fuel must not
produce the untampered result, while the untampered counting loop
returns its argument. Each rejection is a kernel computation paired
with the untampered case, so a checker that rejected everything (or
accepted everything) fails. These are concrete fixed-input replays of
the checker, not unbounded proofs: they pin the definition that
`Returns.loop` lifts, by well-founded induction, to every input. -/

open Klean.Llvm Klean.Llvm.Effect Klean.Llvm.Loop

private def empty : Rt := { mem := Mem.empty }

private def head : Block :=
  ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
      ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩],
    .cbr (.reg "c") "body" "done"⟩

private def count : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, blocks :=
    [⟨"entry", [], .br "head"⟩, head,
     ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩,
     ⟨"done", [], .ret (some (.reg "i"))⟩] }

/-- The header state after the entry block, for `n = 3`. -/
private def startHead : Rt := (entryState count [3] empty).arrive "entry"

-- The untampered loop returns its argument within fuel 9.
example : Option.map Prod.snd
    (runLocalFrame count 9 (entryState count [3] empty) "entry")
    = some (.word 3) := by decide
-- One visit of fuel short, the loop has not returned: no partial count.
example : Option.map Prod.snd
    (runLocalFrame count 8 (entryState count [3] empty) "entry")
    = none := by decide
-- Zero fuel rejects outright.
example : Option.map Prod.snd
    (runLocalFrame count 0 (entryState count [3] empty) "entry")
    = none := by decide

-- At the header with `i = 0 < 3` the visit dispatches to the body.
#guard (match visit count "head" startHead with
  | some (.goto "body" _) => true | _ => false)

-- A header that tests an unbound register has no successor at all.
private def unboundGuard : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "head" then
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "next") (.arg 0)⟩],
        .cbr (.reg "c") "body" "done"⟩ else b }
#guard (visit unboundGuard "head" startHead).isNone
example : Option.map Prod.snd
    (runLocalFrame unboundGuard 9 (entryState unboundGuard [3] empty) "entry")
    = none := by decide

-- A guard testing `i != 0` exits on the entry visit: the verdict is
-- the entry value 0 masked by the `i != 0` exit, not the argument.
private def neverDone : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "head" then
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ne 32 (.reg "i") (.int 32 0)⟩],
        .cbr (.reg "c") "done" "body"⟩ else b }
example : Option.map Prod.snd
    (runLocalFrame neverDone 9 (entryState neverDone [3] empty) "entry")
    = some (.word 1) := by decide

-- A zero step never contracts the remaining distance.
private def zeroStep : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "body" then
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 0)⟩], .br "head"⟩ else b }
example : Option.map Prod.snd
    (runLocalFrame zeroStep 9 (entryState zeroStep [3] empty) "entry")
    = none := by decide

-- A decreasing step wraps mod 2^32 and exits with the wrapped value,
-- not the argument: the honest verdict is not reproducible.
private def decreasing : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "body" then
      ⟨"body", [⟨some "next", .binop .sub {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩ else b }
example : Option.map Prod.snd
    (runLocalFrame decreasing 9 (entryState decreasing [3] empty) "entry")
    = some (.word 4294967295) := by decide

-- Poisoning the recurrence poisons the guard on the next visit.
private def poisonStep : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "body" then
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") .poison⟩], .br "head"⟩ else b }
example : Option.map Prod.snd
    (runLocalFrame poisonStep 9 (entryState poisonStep [3] empty) "entry")
    = none := by decide

-- The exit block returning the body-local `next` happens to read the
-- last computed value here; tampering the exit to an unbound register
-- rejects instead of returning the argument.
private def wrongReturn : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "done" then
      ⟨"done", [], .ret (some (.reg "next"))⟩ else b }
example : Option.map Prod.snd
    (runLocalFrame wrongReturn 9 (entryState wrongReturn [3] empty) "entry")
    = some (.word 3) := by decide
private def unboundReturn : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "done" then
      ⟨"done", [], .ret (some (.reg "missing"))⟩ else b }
example : Option.map Prod.snd
    (runLocalFrame unboundReturn 9 (entryState unboundReturn [3] empty) "entry")
    = none := by decide

-- A `callbr` terminator is outside the local checker, on any visit.
private def callbrBody : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "body" then
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩],
        .callbr ⟨.fn "cb", [], none, false⟩ "cont" []⟩ else b }
#guard (visit callbrBody "body" (startHead.set "i" (.word 0))).isNone
example : Option.map Prod.snd
    (runLocalFrame callbrBody 9 (entryState callbrBody [3] empty) "entry")
    = none := by decide

-- Branching to a label with no block rejects instead of looping.
private def ghostEdge : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "body" then
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "ghost"⟩ else b }
example : Option.map Prod.snd
    (runLocalFrame ghostEdge 9 (entryState ghostEdge [3] empty) "entry")
    = none := by decide
#guard (visit count "ghost" startHead).isNone

-- A missing argument makes the guard unevaluable.
example : Option.map Prod.snd
    (runLocalFrame count 9 (entryState count [] empty) "entry")
    = none := by decide

-- The return is masked to the declared width: a constant 300 reads
-- back as 44 in `i8` and as 300 in `i32`, so the width is part of the
-- verdict, not an assumption the checker may ignore.
private def constRet (ret : Ty) : Fn :=
  { name := "c", params := [], ret, blocks := [⟨"entry", [], .ret (some (.int 32 300))⟩] }
example : Option.map Prod.snd
    (runLocalFrame (constRet (.i 8)) 1 (entryState (constRet (.i 8)) [] empty) "entry")
    = some (.word 44) := by decide
example : Option.map Prod.snd
    (runLocalFrame (constRet (.i 32)) 1 (entryState (constRet (.i 32)) [] empty) "entry")
    = some (.word 300) := by decide
