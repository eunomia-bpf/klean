import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

/-! Negative soundness tests for `ReducedProduct.checkPlan`, the
certificate checker on tampered functions and plans, paired with the
untampered function or plan the same checker accepts. #1834 covers
the shared return/cut/loop-step and summary name/rank/post cases;
this file retains the uniform branch/switch selector toggles, bounded
entry facts, explicit poison/unbound returns, and poison/undef
payloads. The header in `tests/summary/check.py` already
kernel-checks changed functions and `tests/summary/production/reuse.py`
already checks a narrowed cut, so no novelty is claimed there. A
tampered return bound, a missing or mislabelled cut, a loop cut whose
bound the body increments past, a poison store value, an unbound
branch/switch selector, a call whose summary rank or postcondition
is wrong, and a poison or unbound arithmetic operand must all be
rejected. This is scalar summary coverage, not coverage of
void-call composition. -/

-- Return-value tampering: `2 + 3` is exactly `5`, so a postcondition
-- of `4` or `6` (or one that excludes the value) rejects, while the
-- exact postcondition and any widening of it accepts.
private def fnAdd : Fn := ⟨"add", [], .i 8,
  [⟨"entry", [⟨some "y", .binop .add {} 8 (.int 8 2) (.int 8 3)⟩],
    .ret (some (.reg "y"))⟩], false⟩

private def planPost (post : Span) : Plan :=
  { cuts := #[], post := some (some post), bits := 8, uniform := some [] }

example : checkPlan fnAdd (planPost ⟨5, 5⟩) = true := by decide
example : checkPlan fnAdd (planPost ⟨4, 5⟩) = true := by decide
example : checkPlan fnAdd (planPost ⟨5, 6⟩) = true := by decide
example : checkPlan fnAdd (planPost ⟨4, 4⟩) = false := by decide
example : checkPlan fnAdd (planPost ⟨6, 6⟩) = false := by decide
example : checkPlan fnAdd (planPost ⟨5, 4⟩) = false := by decide

-- The postcondition binds the *computed* value, not the terminator
-- text: returning a poison or unbound operand where the literal `5`
-- was accepted rejects at the same postcondition.
example : checkPlan ⟨"poison", [], .i 8,
  [⟨"entry", [], .ret (some .poison)⟩], false⟩ (planPost ⟨5, 5⟩) = false := by decide
example : checkPlan ⟨"unbound", [], .i 8,
  [⟨"entry", [], .ret (some (.reg "x"))⟩], false⟩ (planPost ⟨5, 5⟩) = false := by decide

-- The same addition rejects when either operand is poison or unbound,
-- at the same postcondition the literal operands accept.
private def fnAddOp (op : Val) : Fn := ⟨"add", [], .i 8,
  [⟨"entry", [⟨some "y", .binop .add {} 8 (.int 8 2) op⟩],
    .ret (some (.reg "y"))⟩], false⟩
example : checkPlan (fnAddOp (.int 8 3)) (planPost ⟨5, 5⟩) = true := by decide
example : checkPlan (fnAddOp .poison) (planPost ⟨5, 5⟩) = false := by decide
example : checkPlan (fnAddOp (.reg "x")) (planPost ⟨5, 5⟩) = false := by decide

-- Cut-mode arrivals: `entry` computes `y := 2 + 3` and branches to
-- `exit`, which returns `y`. The exit cut must name the right
-- predecessor and label and carry exactly the bound the computed
-- value meets; a missing cut, a wrong predecessor, a shifted bound,
-- or a cut that drops `y` all reject.
private def fnBr : Fn := ⟨"br", [], .i 8,
  [⟨"entry", [⟨some "y", .binop .add {} 8 (.int 8 2) (.int 8 3)⟩], .br "exit"⟩,
   ⟨"exit", [], .ret (some (.reg "y"))⟩], false⟩

private def planCut (cuts : Array Cut) : Plan :=
  { cuts := cuts, post := some (some ⟨5, 5⟩), bits := 8 }

example : checkPlan fnBr (planCut #[
  ⟨"", "entry", []⟩, ⟨"entry", "exit", [("y", some ⟨5, 5⟩)]⟩]) = true := by decide +kernel
example : checkPlan fnBr (planCut #[]) = false := by decide +kernel
example : checkPlan fnBr (planCut #[⟨"", "entry", []⟩]) = false := by decide +kernel
example : checkPlan fnBr (planCut #[
  ⟨"", "entry", []⟩, ⟨"else", "exit", [("y", some ⟨5, 5⟩)]⟩]) = false := by decide +kernel
example : checkPlan fnBr (planCut #[
  ⟨"", "entry", []⟩, ⟨"entry", "exit", [("y", some ⟨6, 6⟩)]⟩]) = false := by decide +kernel
example : checkPlan fnBr (planCut #[
  ⟨"", "entry", []⟩, ⟨"entry", "exit", [("y", some ⟨4, 4⟩)]⟩]) = false := by decide +kernel
example : checkPlan fnBr (planCut #[
  ⟨"", "entry", []⟩, ⟨"entry", "exit", []⟩]) = false := by decide +kernel

-- A loop cut claiming the induction variable stays `0` is rejected
-- when the body increments it by one; the same cut admits the body
-- that adds `0`. Widening the self-cut to the full word does not
-- rescue the increment: `255 + 1` wraps, so the transfer gives up
-- and the cut no longer covers. The induction variable is carried
-- through a phi with distinct entry/step names.
private def fnLoop (delta : Nat) : Fn := ⟨"loop", [], .i 8,
  [⟨"entry", [⟨some "i0", .binop .add {} 8 (.int 8 0) (.int 8 0)⟩], .br "head"⟩,
   ⟨"head", [⟨some "i", .phi (.i 8) [( (.reg "i0"), "entry"), ((.reg "next"), "head") ]⟩,
             ⟨some "next", .binop .add {} 8 (.reg "i") (.int 8 delta)⟩],
    .br "head"⟩], false⟩

example : checkPlan (fnLoop 0) (planCut #[
  ⟨"", "entry", []⟩,
  ⟨"entry", "head", [("i0", some ⟨0, 0⟩)]⟩,
  ⟨"head", "head", [("i", some ⟨0, 0⟩), ("next", some ⟨0, 0⟩)]]⟩) = true := by decide +kernel
example : checkPlan (fnLoop 1) (planCut #[
  ⟨"", "entry", []⟩,
  ⟨"entry", "head", [("i0", some ⟨0, 0⟩)]⟩,
  ⟨"head", "head", [("i", some ⟨0, 0⟩), ("next", some ⟨0, 0⟩)]]⟩) = false := by decide +kernel
example : checkPlan (fnLoop 0) (planCut #[
  ⟨"", "entry", []⟩,
  ⟨"entry", "head", [("i0", some ⟨0, 0⟩)]⟩,
  ⟨"head", "head", [("i", some ⟨0, 255⟩), ("next", some ⟨0, 255⟩)]]⟩) = true := by decide +kernel
example : checkPlan (fnLoop 1) (planCut #[
  ⟨"", "entry", []⟩,
  ⟨"entry", "head", [("i0", some ⟨0, 0⟩)]⟩,
  ⟨"head", "head", [("i", some ⟨0, 255⟩), ("next", some ⟨0, 255⟩)]]⟩) = false := by decide +kernel

-- With `stores` on, a store whose value cannot be read rejects, even
-- though the same store with a literal value is admitted.
private def fnStore (v : Val) : Fn := ⟨"store", [("p", .ptr)], .void,
  [⟨"entry", [⟨none, .store (.i 8) (.reg "p") v 1⟩], .ret none⟩], false⟩

private def planStores : Plan :=
  { cuts := #[], bits := 8, uniform := some [], stores := true }

example : checkPlan (fnStore (.int 8 1)) planStores = true := by decide
example : checkPlan (fnStore .poison) planStores = false := by decide
example : checkPlan (fnStore .undef) planStores = false := by decide
example : checkPlan (fnStore (.reg "x")) planStores = false := by decide

-- With `selectors` on, an unbound branch or switch selector rejects;
-- dropping the selector check admits the same terminator. A uniform
-- fact on an entry parameter can never be established, since the
-- entry environment is unknown: only the unknown (`none`) bound
-- admits.
private def fnCbr : Fn := ⟨"cbr", [], .void,
  [⟨"entry", [], .cbr (.reg "c") "yes" "no"⟩,
   ⟨"yes", [], .ret none⟩, ⟨"no", [], .ret none⟩], false⟩

private def planUniform (env : Env) (selectors : Bool := true) : Plan :=
  { cuts := #[], bits := 8, uniform := some env, selectors := selectors }

example : checkPlan fnCbr (planUniform []) = false := by decide
example : checkPlan fnCbr (planUniform [] false) = true := by decide

private def fnCbrParam : Fn := ⟨"cbr", [("c", .i 1)], .void,
  [⟨"entry", [], .cbr (.reg "c") "yes" "no"⟩,
   ⟨"yes", [], .ret none⟩, ⟨"no", [], .ret none⟩], false⟩

example : checkPlan fnCbrParam (planUniform [("c", none)]) = true := by decide
example : checkPlan fnCbrParam (planUniform [("c", some ⟨0, 0⟩)]) = false := by decide

private def fnSwitch : Fn := ⟨"switch", [("n", .i 8)], .void,
  [⟨"entry", [], .switch (.reg "n") "other" [⟨2, "two"⟩]⟩,
   ⟨"two", [], .ret none⟩, ⟨"other", [], .ret none⟩], false⟩

example : checkPlan fnSwitch (planUniform [("n", none)]) = true := by decide
example : checkPlan fnSwitch (planUniform [("n", some ⟨2, 2⟩)]) = false := by decide
example : checkPlan fnSwitch (planUniform []) = false := by decide
example : checkPlan fnSwitch (planUniform [] false) = true := by decide

-- A call is admitted only through a summary row whose rank the
-- caller's plan reaches and whose postcondition the return meets:
-- a higher rank, a shifted postcondition, or a misnamed callee
-- fails to establish the caller's post, rather than rejecting the
-- call itself (`summary`/`callValue` read only the row's rank and
-- post). The row's body is a separate gate: `checkTable` replays
-- it. The callee returns `7` for arbitrary inputs, so the row's
-- entry cut imposes no bound on `x` (`Row.plan` would otherwise
-- start `checkPlan` at the unknown entry bound and `covers` would
-- reject any literal bound against it before replaying the body).
private def fnCount : Fn := ⟨"count", [("x", .i 32)], .i 32,
  [⟨"entry", [⟨some "y", .binop .add {} 32 (.int 32 0) (.int 32 7)⟩],
    .ret (some (.reg "y"))⟩], false⟩

private def rowCount (post : Span) : Row :=
  ⟨fnCount, [], 1, some (some post), true⟩

private def planCall (post : Span) (table : Table) (rank : Nat) : Plan :=
  { cuts := #[], table := table, rank := rank,
    post := some (some post), bits := 32, uniform := some [] }

private def fnCall (name : String) : Fn := ⟨"caller", [], .i 32,
  [⟨"entry", [⟨some "r",
    .call ⟨.fn name, [.int 32 1], some (.i 32), false⟩⟩],
    .ret (some (.reg "r"))⟩], false⟩

example : checkPlan (fnCall "count") (planCall ⟨7, 7⟩ [rowCount ⟨7, 7⟩] 1) = true := by decide
example : checkPlan (fnCall "count") (planCall ⟨6, 8⟩ [rowCount ⟨7, 7⟩] 1) = true := by decide
example : checkPlan (fnCall "count") (planCall ⟨7, 7⟩ [rowCount ⟨7, 7⟩] 0) = false := by decide
example : checkPlan (fnCall "count") (planCall ⟨7, 7⟩ [rowCount ⟨8, 8⟩] 1) = false := by decide
example : checkPlan (fnCall "count") (planCall ⟨7, 7⟩ [rowCount ⟨6, 6⟩] 1) = false := by decide
example : checkPlan (fnCall "count") (planCall ⟨7, 6⟩ [rowCount ⟨7, 7⟩] 1) = false := by decide
example : checkPlan (fnCall "other") (planCall ⟨7, 7⟩ [rowCount ⟨7, 7⟩] 1) = false := by decide
example : checkPlan (fnCall "count") (planCall ⟨7, 7⟩ [] 1) = false := by decide
example : checkTable [rowCount ⟨7, 7⟩] = true := by decide +kernel
example : checkTable [rowCount ⟨8, 8⟩] = false := by decide +kernel
