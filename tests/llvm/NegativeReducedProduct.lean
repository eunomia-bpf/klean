import Solver.Llvm.ReducedProduct

/-! Negative soundness tests for the reduced-product certificate checker
(`checkPlan` / `check`), which no other negative suite exercises: a plan
whose `post` is narrowed past the value the body computes, a loop whose
back-edge cut is widened or tightened past the guard-derived refinement,
a callee summary whose rank or post is tampered, a `switch` missing a
reachable successor cut, or a store flagged `stores` but carrying an
unbounded value must be rejected, while the untampered plan verifies.
Cuts bind the *source* name of a `phi` incoming edge, and an entry cut
must admit the unbounded parameter environment, so the honest fixtures
below use those forms; the tampered forms break exactly one axis each. -/

open Klean.Llvm Klean.Llvm.Reduced

-- A constant body: `y = 3 + 4`, return `y`. The `post` must cover 7.
private def fConst : Fn := { name := "c", params := [], ret := .i 8, blocks := [
  ⟨"entry", [⟨some "y", .binop .add {} 8 (.int 8 3) (.int 8 4)⟩],
    .ret (some (.reg "y"))⟩] }

private def constPlan (post : Value) : Plan :=
  { cuts := #[{ pred := "", label := "entry", regs := [] }], post := post, bits := 8 }

private def plan1 (cut : Cut) (post : Value) : Plan :=
  { cuts := #[cut], post := post, bits := 8 }

example : checkPlan fConst (constPlan (some (some ⟨7, 7⟩))) = true := by decide +kernel
example : checkPlan fConst (constPlan (some (some ⟨0, 7⟩))) = true := by decide +kernel
example : checkPlan fConst (constPlan (some (some ⟨7, 8⟩))) = true := by decide +kernel
example : checkPlan fConst (constPlan none) = true := by decide +kernel
-- `post` excluding 7 on either side, or an empty span, rejects.
example : checkPlan fConst (constPlan (some (some ⟨6, 6⟩))) = false := by decide +kernel
example : checkPlan fConst (constPlan (some (some ⟨8, 8⟩))) = false := by decide +kernel
example : checkPlan fConst (constPlan (some (some ⟨7, 6⟩))) = false := by decide +kernel
-- A cut naming the wrong predecessor or label, or no cut at all, rejects.
example : checkPlan fConst (plan1 { pred := "x", label := "entry", regs := [] }
    (some (some ⟨7, 7⟩))) = false := by decide +kernel
example : checkPlan fConst (plan1 { pred := "", label := "other", regs := [] }
    (some (some ⟨7, 7⟩))) = false := by decide +kernel
example : checkPlan fConst { cuts := #[], post := some (some ⟨7, 7⟩), bits := 8 } =
    false := by decide +kernel
-- A cut that spuriously bounds a register the body has not defined yet
-- admits no replay: the entry cut must be empty for this body.
example : checkPlan fConst (plan1 { pred := "", label := "entry", regs := [("y", some ⟨0, 0⟩)] } (some (some ⟨7, 7⟩))) = false := by decide +kernel
-- The `check` (list-of-cuts) form imposes no `post`, but still rejects a
-- misplaced cut.
example : check fConst [{ pred := "", label := "entry", regs := [] }] = true := by
  decide +kernel
example : check fConst [{ pred := "x", label := "entry", regs := [] }] = false := by
  decide +kernel

-- Counting loop: `i` starts at 0, `next = i + 1`, loop while `next < 10`,
-- return `next`. The back-edge cut bounds the `next` incoming source.
private def fLoop : Fn := { name := "lp", params := [], ret := .i 8, blocks := [
  ⟨"entry", [⟨some "i0", .binop .add {} 8 (.int 8 0) (.int 8 0)⟩], .br "head"⟩,
  ⟨"head", [⟨some "i", .phi (.i 8) [(.reg "i0", "entry"), (.reg "next", "head")]⟩,
            ⟨some "next", .binop .add {} 8 (.reg "i") (.int 8 1)⟩,
            ⟨some "c", .icmp .ult (.int 8) (.reg "next") (.int 8 10)⟩],
     .cbr (.reg "c") "head" "exit"⟩,
  ⟨"exit", [], .ret (some (.reg "next"))⟩] }

private def loopCuts (back : Span) (exit : Span) (entryI0 : Span) : Array Cut := #[
  { pred := "", label := "entry", regs := [] },
  { pred := "entry", label := "head", regs := [("i0", some entryI0)] },
  { pred := "head", label := "head", regs := [("next", some back)] },
  { pred := "head", label := "exit", regs := [("next", some exit)] }]

private def loopPlan (back : Span) (exit : Span) (entryI0 : Span) (post : Value) : Plan :=
  { cuts := loopCuts back exit entryI0, post := post, bits := 8 }

example : checkPlan fLoop (loopPlan ⟨1, 9⟩ ⟨10, 10⟩ ⟨0, 0⟩ (some (some ⟨10, 10⟩))) =
    true := by decide +kernel
example : checkPlan fLoop (loopPlan ⟨1, 9⟩ ⟨10, 10⟩ ⟨0, 0⟩ none) = true := by
  decide +kernel
-- Widening the back-edge cut admits a `next` of 10 that the guard
-- refinement excludes; tightening it drops a reachable `next`.
example : checkPlan fLoop (loopPlan ⟨1, 10⟩ ⟨10, 10⟩ ⟨0, 0⟩ (some (some ⟨10, 10⟩))) =
    false := by decide +kernel
example : checkPlan fLoop (loopPlan ⟨1, 8⟩ ⟨10, 10⟩ ⟨0, 0⟩ (some (some ⟨10, 10⟩))) =
    false := by decide +kernel
example : checkPlan fLoop (loopPlan ⟨2, 9⟩ ⟨10, 10⟩ ⟨0, 0⟩ (some (some ⟨10, 10⟩))) =
    false := by decide +kernel
-- A first-iteration seed above 0 reaches the head with a `next` the
-- back-edge cut still admits, but the entry cut is the one that pins it.
example : checkPlan fLoop (loopPlan ⟨1, 9⟩ ⟨10, 10⟩ ⟨1, 1⟩ (some (some ⟨10, 10⟩))) =
    false := by decide +kernel
-- The exit cut and the `post` are pinned to the guard's false arm.
example : checkPlan fLoop (loopPlan ⟨1, 9⟩ ⟨9, 10⟩ ⟨0, 0⟩ (some (some ⟨10, 10⟩))) =
    false := by decide +kernel
example : checkPlan fLoop (loopPlan ⟨1, 9⟩ ⟨10, 10⟩ ⟨0, 0⟩ (some (some ⟨10, 9⟩))) =
    false := by decide +kernel
-- Dropping the back-edge cut leaves the loop's second visit unadmitted.
example : checkPlan fLoop { cuts := #[{ pred := "", label := "entry", regs := [] }, { pred := "entry", label := "head", regs := [("i0", some ⟨0, 0⟩)] }, { pred := "head", label := "exit", regs := [("next", some ⟨10, 10⟩)] }], post := some (some ⟨10, 10⟩), bits := 8 } = false := by decide +kernel
-- Tampering the guard bound or the step in the function itself breaks
-- the honest plan, even though the plan is unchanged.
private def fLoop9 : Fn := { name := "lp", params := [], ret := .i 8, blocks := [
  ⟨"entry", [⟨some "i0", .binop .add {} 8 (.int 8 0) (.int 8 0)⟩], .br "head"⟩,
  ⟨"head", [⟨some "i", .phi (.i 8) [(.reg "i0", "entry"), (.reg "next", "head")]⟩,
            ⟨some "next", .binop .add {} 8 (.reg "i") (.int 8 1)⟩,
            ⟨some "c", .icmp .ult (.int 8) (.reg "next") (.int 8 9)⟩],
     .cbr (.reg "c") "head" "exit"⟩,
  ⟨"exit", [], .ret (some (.reg "next"))⟩] }
example : checkPlan fLoop9 (loopPlan ⟨1, 9⟩ ⟨10, 10⟩ ⟨0, 0⟩ (some (some ⟨10, 10⟩))) =
    false := by decide +kernel
private def fLoop2 : Fn := { name := "lp", params := [], ret := .i 8, blocks := [
  ⟨"entry", [⟨some "i0", .binop .add {} 8 (.int 8 0) (.int 8 0)⟩], .br "head"⟩,
  ⟨"head", [⟨some "i", .phi (.i 8) [(.reg "i0", "entry"), (.reg "next", "head")]⟩,
            ⟨some "next", .binop .add {} 8 (.reg "i") (.int 8 2)⟩,
            ⟨some "c", .icmp .ult (.int 8) (.reg "next") (.int 8 10)⟩],
     .cbr (.reg "c") "head" "exit"⟩,
  ⟨"exit", [], .ret (some (.reg "next"))⟩] }
example : checkPlan fLoop2 (loopPlan ⟨1, 9⟩ ⟨10, 10⟩ ⟨0, 0⟩ (some (some ⟨10, 10⟩))) =
    false := by decide +kernel

-- Callee summary: `c` returns the constant 42. The caller returns the
-- call result, so its `post` is exactly what the table row claims.
private def calleeFn : Fn := { name := "c", params := [], ret := .i 8, blocks := [
  ⟨"entry", [], .ret (some (.int 8 42))⟩] }
private def calleeRow (post : Value) (rank : Nat) : Row :=
  { fn := calleeFn, cuts := [{ pred := "", label := "entry", regs := [] }],
    rank := rank, post := post, selectors := true }
private def callerFn : Fn := { name := "caller", params := [], ret := .i 8, blocks := [
  ⟨"entry", [⟨some "v", .call { callee := .fn "c", args := [], ret := some (.i 8) }⟩],
    .ret (some (.reg "v"))⟩] }
private def callerPlan (row : Row) (rank : Nat) : Plan :=
  { cuts := #[{ pred := "", label := "entry", regs := [] }], table := [row],
    rank := rank, post := some (some ⟨42, 42⟩), bits := 8 }

example : checkPlan callerFn (callerPlan (calleeRow (some (some ⟨42, 42⟩)) 0) 0) = true := by
  decide +kernel
-- A row whose post excludes 42, or claims nothing, cannot discharge
-- the caller's `post`.
example : checkPlan callerFn (callerPlan (calleeRow (some (some ⟨41, 42⟩)) 0) 0) = false := by
  decide +kernel
example : checkPlan callerFn (callerPlan (calleeRow none 0) 0) = false := by
  decide +kernel
-- A row ranked above the caller's rank is not yet available.
example : checkPlan callerFn (callerPlan (calleeRow (some (some ⟨42, 42⟩)) 1) 0) = false := by
  decide +kernel
example : checkPlan callerFn (callerPlan (calleeRow (some (some ⟨42, 42⟩)) 1) 1) = true := by
  decide +kernel
-- The callee's own plan rejects a post it does not compute.
example : checkPlan calleeFn (plan1 { pred := "", label := "entry", regs := [] }
    (some (some ⟨42, 41⟩))) = false := by decide +kernel
example : checkPlan calleeFn (plan1 { pred := "", label := "entry", regs := [] }
    (some (some ⟨42, 42⟩))) = true := by decide +kernel
-- An unknown callee, or a call to the wrong name, has no summary.
example : checkPlan callerFn (plan1 { pred := "", label := "entry", regs := [] }
    (some (some ⟨42, 42⟩))) = false := by decide +kernel
example : checkPlan callerFn (plan1 { pred := "", label := "entry", regs := [] } none) =
    true := by decide +kernel
private def callerBad : Fn := { name := "caller", params := [], ret := .i 8, blocks := [
  ⟨"entry", [⟨some "v", .call { callee := .fn "nope", args := [], ret := some (.i 8) }⟩],
    .ret (some (.reg "v"))⟩] }
example : checkPlan callerBad (callerPlan (calleeRow (some (some ⟨42, 42⟩)) 0) 0) = false := by
  decide +kernel

-- A `switch` on a parameter: with `selectors := false` the entry replay
-- needs a cut for both the case and the default; dropping either, or
-- mislabelling a cut's predecessor, rejects. The `post` is pinned to
-- the union of the two returns.
private def fSw : Fn := { name := "sw", params := [("s", .i 8)], ret := .i 8, blocks := [
  ⟨"entry", [], .switch (.reg "s") "dflt" [⟨1, "one"⟩]⟩,
  ⟨"one", [], .ret (some (.int 8 1))⟩,
  ⟨"dflt", [], .ret (some (.int 8 9))⟩] }
private def swPlan (cuts : Array Cut) (post : Value) : Plan :=
  { cuts := cuts, post := post, bits := 8, selectors := false }
private def swBoth : Array Cut := #[
  { pred := "", label := "entry", regs := [] },
  { pred := "entry", label := "one", regs := [] },
  { pred := "entry", label := "dflt", regs := [] }]

example : checkPlan fSw (swPlan swBoth (some (some ⟨0, 9⟩))) = true := by decide +kernel
example : checkPlan fSw (swPlan swBoth none) = true := by decide +kernel
example : checkPlan fSw (swPlan #[
    { pred := "", label := "entry", regs := [] },
    { pred := "entry", label := "one", regs := [] }] (some (some ⟨0, 9⟩))) = false := by
  decide +kernel
example : checkPlan fSw (swPlan #[
    { pred := "", label := "entry", regs := [] },
    { pred := "entry", label := "dflt", regs := [] }] (some (some ⟨0, 9⟩))) = false := by
  decide +kernel
example : checkPlan fSw (swPlan #[
    { pred := "", label := "entry", regs := [] },
    { pred := "nope", label := "one", regs := [] },
    { pred := "entry", label := "dflt", regs := [] }] (some (some ⟨0, 9⟩))) = false := by
  decide +kernel
example : checkPlan fSw (swPlan swBoth (some (some ⟨1, 1⟩))) = false := by decide +kernel
example : checkPlan fSw (swPlan swBoth (some (some ⟨9, 9⟩))) = false := by decide +kernel
-- With `selectors := true` the unbounded parameter selector itself
-- rejects, regardless of the cuts.
example : checkPlan fSw { cuts := swBoth, post := some (some ⟨0, 9⟩), bits := 8, selectors := true } = false := by decide +kernel

-- A `store` under `stores := true` needs the stored value to be present
-- in the entry cut's environment: dropping `v` from the cut rejects,
-- dropping the flag accepts the same body. (A `none` bound still counts
-- as present; a bounded `v` fails earlier, on the unbounded parameter
-- environment the entry cut must admit.)
private def fStore : Fn := { name := "st", params := [("p", .ptr), ("v", .i 8)], ret := .void, blocks := [⟨"entry", [⟨none, .store (.i 8) (.reg "p") (.reg "v") 0⟩], .ret none⟩] }
private def storePlan (regs : Env) (stores : Bool) : Plan :=
  { cuts := #[{ pred := "", label := "entry", regs := regs }], post := none, bits := 0, stores := stores }

example : checkPlan fStore (storePlan [("p", none), ("v", none)] true) = true := by decide +kernel
example : checkPlan fStore (storePlan [("p", none)] true) = false := by decide +kernel
example : checkPlan fStore (storePlan [("p", none)] false) = true := by decide +kernel
example : checkPlan fStore (storePlan [] true) = false := by decide +kernel
example : checkPlan fStore (storePlan [] false) = true := by decide +kernel
example : checkPlan fStore (storePlan [("p", none), ("v", some ⟨0, 3⟩)] true) = false := by decide +kernel
