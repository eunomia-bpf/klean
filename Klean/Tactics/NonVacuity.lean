import SafeCompCert.CsemDirect.Exec.Run
import SafeCompCert.NameIdent

/-!
Reusable non-vacuity combinators: structural value checks for argument
witnesses and the bridge from a kernel-computed reachability check to
`FunPreReached`.  These factor the per-spec boilerplate of
`Klean/Proofs/NonVacuity.lean`.
-/
namespace Klean.Tactics

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec
open SafeCompCert.NameIdent

/-- Structural equality on `Val` (`DecidableEq` is not available in CompCert). -/
def valEq : Val → Val → Bool
  | .Vint a, .Vint b => a == b
  | .Vlong a, .Vlong b => a == b
  | .Vptr a1 o1, .Vptr a2 o2 => a1 == a2 && o1 == o2
  | .Vundef, .Vundef => true
  | .Vfloat a, .Vfloat b => a == b
  | .Vsingle a, .Vsingle b => a == b
  | _, _ => false

theorem valEq_eq {a b : Val} (h : valEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [valEq]

/-- Single-word integer argument check (signed or unsigned wording). -/
def argVint (m : Mem) (args : List Val) (v : Int) : Bool :=
  match args with
  | [Val.Vint a] => a == Wrd.repr 32 v
  | _ => false

theorem argVint_sound {m : Mem} {args : List Val} {v : Int}
    (h : argVint m args v = true) : args = [Val.Vint (Wrd.repr 32 v)] := by
  unfold argVint at h
  split at h
  · rename_i a
    have : a = Wrd.repr 32 v := of_decide_eq_true h
    simp [this]
  · cases h

/-- Single-word 64-bit argument check. -/
def argVlong (m : Mem) (args : List Val) (v : Int) : Bool :=
  match args with
  | [Val.Vlong a] => a == Wrd.repr 64 v
  | _ => false

theorem argVlong_sound {m : Mem} {args : List Val} {v : Int}
    (h : argVlong m args v = true) : args = [Val.Vlong (Wrd.repr 64 v)] := by
  unfold argVlong at h
  split at h
  · rename_i a
    have : a = Wrd.repr 64 v := of_decide_eq_true h
    simp [this]
  · cases h

/-- Bridge: a kernel-computed check witnessing the precondition yields
`FunPreReached`. -/
theorem preReached_bridge {S : ExtSpec} {ext : ExtExec} (hext : ExtSound S ext)
    {p : CsyntaxProgram} {f : String} {X : Type} {Pre : Mem → List Val → X → Prop}
    {chk : Mem → List Val → Bool} (hchk : ∀ m args, chk m args = true → ∃ x, Pre m args x)
    {fuel₁ fuel₂ : Nat}
    (h : checkPreReachedId ext p (NameIdent.ofString f) chk fuel₁ fuel₂ = true) :
    FunPreReached S p f Pre :=
  preReached_of_check hext hchk h

end Klean.Tactics
