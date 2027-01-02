import Solver.Llvm.ReducedProduct

open Klean.Llvm Klean.Llvm.Reduced

/-! Negative soundness tests for `ReducedProduct.checkPlan`, the
certificate checker every other suite exercises only through its
soundness theorems: no existing test feeds it a tampered function or
plan. A tampered return bound, a missing or mislabelled cut, a loop
cut whose bound the body increments past, a poison store value, an
unbound branch/switch selector, a call whose summary rank or
postcondition is wrong, and a poison or unbound arithmetic operand
must all be rejected, each paired with the untampered function or
plan that the same checker accepts. -/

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
-- and the cut no longer covers.
private def fnLoop0 : Fn := ⟨"loop", [], .i 8,
  [⟨"entry", [⟨some "i", .binop .add {} 8 (.int 8 0) (.int 8 0)⟩], .br "head"⟩,
   ⟨"head", [⟨some "i", .binop .add {} 8 (.reg "i") (.int 8 0)⟩],
    .br "head"⟩], false⟩

private def fnLoop1 : Fn := ⟨"loop", [], .i 8,
  [⟨"entry", [⟨some "i", .binop .add {} 8 (.int 8 0) (.int 8 0)⟩], .br "head"⟩,
   ⟨"head", [⟨some "i", .binop .add {} 8 (.reg "i") (.int 8 1)⟩],
    .br "head"⟩], false⟩

example : checkPlan fnLoop0 (planCut #[
  ⟨"", "entry", []⟩,
  ⟨"entry", "head", [("i", some ⟨0, 0⟩)]⟩,
  ⟨"head", "head", [("i", some ⟨0, 0⟩)]⟩]) = true := by decide +kernel
example : checkPlan fnLoop1 (planCut #[
  ⟨"", "entry", []⟩,
  ⟨"entry", "head", [("i", some ⟨0, 0⟩)]⟩,
  ⟨"head", "head", [("i", some ⟨0, 0⟩)]⟩]) = false := by decide +kernel
example : checkPlan fnLoop0 (planCut #[
  ⟨"", "entry", []⟩,
  ⟨"entry", "head", [("i", some ⟨0, 0⟩)]⟩,
  ⟨"head", "head", [("i", some ⟨0, 255⟩)]⟩]) = true := by decide +kernel
example : checkPlan fnLoop1 (planCut #[
  ⟨"", "entry", []⟩,
  ⟨"entry", "head", [("i", some ⟨0, 0⟩)]⟩,
  ⟨"head", "head", [("i", some ⟨0, 255⟩)]⟩]) = false := by decide +kernel

-- With `stores` on, a store whose value cannot be read rejects, even
-- though the same store with a literal value is admitted.
private def fnStore (v : Val) : Fn := ⟨"store", [], .i 8,
  [⟨"entry", [⟨none, .store (.i 8) (.reg "q") v 1⟩], .ret none⟩], false⟩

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
private def fnCbr : Fn := ⟨"cbr", [], .i 8,
  [⟨"entry", [], .cbr (.reg "c") "yes" "no"⟩,
   ⟨"yes", [], .ret none⟩, ⟨"no", [], .ret none⟩], false⟩

private def planUniform (env : Env) (selectors : Bool := true) : Plan :=
  { cuts := #[], bits := 8, uniform := some env, selectors := selectors }

example : checkPlan fnCbr (planUniform []) = false := by decide
example : checkPlan fnCbr (planUniform [] false) = true := by decide

private def fnCbrParam : Fn := ⟨"cbr", [("c", .i 1)], .i 8,
  [⟨"entry", [], .cbr (.reg "c") "yes" "no"⟩,
   ⟨"yes", [], .ret none⟩, ⟨"no", [], .ret none⟩], false⟩

example : checkPlan fnCbrParam (planUniform [("c", none)]) = true := by decide
example : checkPlan fnCbrParam (planUniform [("c", some ⟨0, 0⟩)]) = false := by decide

private def fnSwitch : Fn := ⟨"switch", [("n", .i 8)], .i 8,
  [⟨"entry", [], .switch (.reg "n") "other" [⟨2, "two"⟩]⟩,
   ⟨"two", [], .ret none⟩, ⟨"other", [], .ret none⟩], false⟩

example : checkPlan fnSwitch (planUniform [("n", none)]) = true := by decide
example : checkPlan fnSwitch (planUniform [("n", some ⟨2, 2⟩)]) = false := by decide
example : checkPlan fnSwitch (planUniform []) = false := by decide
example : checkPlan fnSwitch (planUniform [] false) = true := by decide

-- A call is admitted only through a summary row whose rank the
-- caller's plan reaches and whose postcondition the return meets: a
-- higher rank, a shifted postcondition, or a misnamed callee rejects.
private def rowCount (post : Span) : Row :=
  ⟨⟨"count", [], .i 32, [], false⟩, [], 1, some (some post), true⟩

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
