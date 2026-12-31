import SafeCompCert.CsemDirect.WP.Tactics
import Solver.Tactics.BitArith

/-!
Reusable step rules for the `CsemDirect` WP calculus: simple rvalue steps,
`Eseqand`/`Eparen` wrappers at an arbitrary context, and a general
`while`-loop rule over an arbitrary state invariant.
-/
namespace Klean.Tactics

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP

/-- Evaluate a simple expression and continue with its value. -/
theorem wp_simple_at {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace}
    {f : Function} {e : CEnv} {m : Mem} {k : Cont} {r : Expr} {v : Val}
    (hs : Cstrategy.Simple r = true) (hnv : ∀ v ty, r ≠ .Eval v ty)
    (hev : Cstrategy.EvalSimpleRvalue c.ge e m r v)
    (hw : Wp c Q n t (.ExprState f (.Eval v r.typeof) k e m)) :
    Wp c Q n t (.ExprState f r k e m) :=
  wp_simple hs hnv hev hw

/-- `r1 && r2` when `r1` evaluates to `true`: the strategy continues with
`Eparen r2 typeBool ty` at the same context. -/
theorem wp_seqand_at_true {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat}
    {t : Trace} {f : Function} {e : CEnv} {m : Mem} {k : Cont}
    {a : Expr} {C : Expr → Expr} {r1 r2 : Expr} {ty : CType}
    (hf : Exec.findRedex .RV a = some (C, .Eseqand r1 r2 ty))
    (hev : Cstrategy.EvalSimpleRvalue c.ge e m r1 (Val.ofBool true))
    (hb : boolVal (Val.ofBool true) r1.typeof m = some true)
    (hw : Wp c Q n t (.ExprState f (C (.Eparen r2 typeBool ty)) k e m)) :
    Wp c Q n t (.ExprState f a k e m) :=
  wp_seqand_at hf hev hb (by simpa using hw)

/-- `r1 && r2` when `r1` evaluates to `false`: the strategy continues with
the constant zero. -/
theorem wp_seqand_at_false {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat}
    {t : Trace} {f : Function} {e : CEnv} {m : Mem} {k : Cont}
    {a : Expr} {C : Expr → Expr} {r1 r2 : Expr} {ty : CType}
    (hf : Exec.findRedex .RV a = some (C, .Eseqand r1 r2 ty))
    (hev : Cstrategy.EvalSimpleRvalue c.ge e m r1 (Val.ofBool false))
    (hb : boolVal (Val.ofBool false) r1.typeof m = some false)
    (hw : Wp c Q n t (.ExprState f (C (.Eval (.Vint 0) ty)) k e m)) :
    Wp c Q n t (.ExprState f a k e m) :=
  wp_seqand_at hf hev hb (by simpa using hw)

/-- `(r : tycast : ty)` at a context. -/
theorem wp_paren_at_cast {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat}
    {t : Trace} {f : Function} {e : CEnv} {m : Mem} {k : Cont}
    {a : Expr} {C : Expr → Expr} {r : Expr} {tycast ty : CType} {v1 v : Val}
    (hf : Exec.findRedex .RV a = some (C, .Eparen r tycast ty))
    (hev : Cstrategy.EvalSimpleRvalue c.ge e m r v1)
    (hc : semCast v1 r.typeof tycast m = some v)
    (hw : Wp c Q n t (.ExprState f (C (.Eval v ty)) k e m)) :
    Wp c Q n t (.ExprState f a k e m) :=
  wp_paren_at hf hev hc hw

/-- `if (b) s1 else s2` with a known boolean. -/
theorem wp_if_bool {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace}
    {f : Function} {e : CEnv} {m : Mem} {k : Cont} {s1 s2 : Statement}
    {v : Val} {ty : CType} {b : Bool} (hb : boolVal v ty m = some b) :
    Wp c Q n t (.State f (if b then s1 else s2) k e m) →
    Wp c Q n t (.ExprState f (.Eval v ty) (.Kifthenelse s1 s2 k) e m) := by
  cases b
  · intro hw
    exact wp_val_if hb (fun h => absurd h (by decide)) (fun _ => hw)
  · intro hw
    exact wp_val_if hb (fun _ => hw) (fun h => absurd h (by decide))

/-- Identical `if` branches. -/
theorem wp_if_same {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace}
    {f : Function} {e : CEnv} {m : Mem} {k : Cont} {s : Statement}
    {v : Val} {ty : CType} {b : Bool} (hb : boolVal v ty m = some b)
    (hw : Wp c Q n t (.State f s k e m)) :
    Wp c Q n t (.ExprState f (.Eval v ty) (.Kifthenelse s s k) e m) := by
  cases b
  · exact wp_val_if hb (fun h => absurd h (by decide)) (fun _ => hw)
  · exact wp_val_if hb (fun _ => hw) (fun h => absurd h (by decide))

/-- A `while` loop with an arbitrary state invariant: to prove the judgement at
the loop head for all indices, prove it at `n + 1` assuming it at `n` for the
invariant states.  Each iteration consumes one `wp_later`. -/
theorem wp_while_inv {c : Ctx} {Q : Trace → Val → Mem → Prop}
    {I : Trace → CState → Prop}
    (h : ∀ n, (∀ t s, I t s → Wp c Q n t s) → ∀ t s, I t s → Wp c Q (n + 1) t s) :
    ∀ n t s, I t s → Wp c Q n t s :=
  fun n t s hs => wp_ind h n t s hs

/-- Loop exits merge `trace` append associativity. -/
theorem wp_while_exit {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace}
    {f : Function} {e : CEnv} {m : Mem} {k : Cont} {s : Statement}
    (hw : Wp c Q n t (.State f .Sskip k e m)) :
    Wp c Q n t (.State f (Statement.Sskip) k e m) := hw

end Klean.Tactics
