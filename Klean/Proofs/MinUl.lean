import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.WP.Ints
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import Klean.Testing.MinUlSrc
import Klean.Testing.MinUlProg

/-!
WP proof for the unmodified kernel helper extract `c/kernel/min_ul.c`
(`min` over `unsigned long`, used by `ringbuf_avail_data_sz` in
`kernel/bpf/ringbuf.c`: `return a < b ? a : b;`).

Spec: for arbitrary 64-bit unsigned `a, b`, the function returns `min(a, b)`.
-/
namespace Klean.MinUl

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.MinUlSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.MinUl.p

theorem wf : VerifierWF.Wf Klean.Testing.MinUlSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.MinUl.p Klean.Testing.MinUlSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.MinUl.p Klean.Testing.MinUlSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "min_ul") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_min_ul) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "min_ul") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_min_ul := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

/-- `min_ul` specification: minimum of two 64-bit unsigned words. -/
def minSpec : Spec.{0} where
  X := Int × Int
  Pre := fun _ args x =>
    UR 64 x.1 ∧ UR 64 x.2 ∧
      args = [Val.Vlong (Wrd.repr 64 x.1), Val.Vlong (Wrd.repr 64 x.2)]
  Post := fun x _ _ t v _ =>
    t = E0 ∧ v = Val.Vlong (Wrd.repr 64 (if x.1 < x.2 then x.1 else x.2))

theorem cmpOlt_vlong {m : Mem} {a b : Int} (ha : UR 64 a) (hb : UR 64 b) :
    semBinaryOperation (PTree.empty : CompositeEnv) BinaryOperation.Olt
      (Val.Vlong (Wrd.repr 64 a)) T3 (Val.Vlong (Wrd.repr 64 b)) T3 m =
      some (Val.ofBool (decide (a < b))) := by
  have hc1 : semCast (Val.Vlong (Wrd.repr 64 a)) T3 T3 m = some (Val.Vlong (Wrd.repr 64 a)) := by
    show semCast (Val.Vlong (Wrd.repr 64 a)) T3 T3 m = _
    unfold semCast
    rw [show classifyCast T3 T3 = CastCase.pointer from rfl]
    simp [Archi.ptr64]
  have hc2 : semCast (Val.Vlong (Wrd.repr 64 b)) T3 T3 m = some (Val.Vlong (Wrd.repr 64 b)) := by
    show semCast (Val.Vlong (Wrd.repr 64 b)) T3 T3 m = _
    unfold semCast
    rw [show classifyCast T3 T3 = CastCase.pointer from rfl]
    simp [Archi.ptr64]
  show (match semCast (Val.Vlong (Wrd.repr 64 a)) T3 T3 m,
      semCast (Val.Vlong (Wrd.repr 64 b)) T3 T3 m with
    | some v1', some v2' =>
      some (Val.ofBool (Wrd.cmpu Comparison.Clt
        (match v1' with | Val.Vlong n1 => n1 | _ => Wrd.repr 64 0)
        (match v2' with | Val.Vlong n2 => n2 | _ => Wrd.repr 64 0)))
    | _, _ => none) = some (Val.ofBool (decide (a < b)))
  rw [hc1, hc2]
  simp only [Wrd.cmpu, ltu_repr ha hb]

theorem min_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, minSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_min_ul) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (minSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_min_ul) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨hx1, hx2, hargs⟩
  subst hargs
  apply wp_entry_loc (f := fn_min_ul)
  · show entryCheck (globalenvC p).genvCenv fn_min_ul = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_min_ul = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_min_ul
    csp_steps
    let vs := entryVals fn_min_ul [Val.Vlong (Wrd.repr 64 x.1), Val.Vlong (Wrd.repr 64 x.2)]
    have hidx0 : idx fn_min_ul 74 = 0 := by rfl
    have hidx1 : idx fn_min_ul 75 = 1 := by rfl
    have hget0 : e.get 74 = some (m.nextblock + 0, T3) := by
      have := hL.get (x := 74) (ty := T3) (by decide) (by rfl) (by rfl)
      simpa [hidx0] using this
    have hget1 : e.get 75 = some (m.nextblock + 1, T3) := by
      have := hL.get (x := 75) (ty := T3) (by decide) (by rfl) (by rfl)
      simpa [hidx1] using this
    have hv0 : vs[0]? = some (some (Val.Vlong (Wrd.repr 64 x.1))) := by rfl
    have hv1 : vs[1]? = some (some (Val.Vlong (Wrd.repr 64 x.2))) := by rfl
    have harg0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 74 T3) T3) (Val.Vlong (Wrd.repr 64 x.1)) :=
      ev_frame hL.frame hget0 (by decide) (by rfl) (by rfl) (by rfl) hv0
    have harg1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 75 T3) T3) (Val.Vlong (Wrd.repr 64 x.2)) :=
      ev_frame hL.frame hget1 (by decide) (by rfl) (by rfl) (by rfl) hv1
    have hcmp : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Olt (Expr.Evalof (Expr.Evar 74 T3) T3)
          (Expr.Evalof (Expr.Evar 75 T3) T3) T7)
        (Val.ofBool (decide (x.1 < x.2))) :=
      ev_binop harg0 harg1 (cmpOlt_vlong hx1 hx2)
    have hb : boolVal (Val.ofBool (decide (x.1 < x.2))) T7 m₂ =
        some (decide (x.1 < x.2)) := boolVal_ofBool _ _ _ _
    apply wp_condition_at (a := Expr.Econdition
        (Expr.Ebinop BinaryOperation.Olt (Expr.Evalof (Expr.Evar 74 T3) T3)
          (Expr.Evalof (Expr.Evar 75 T3) T3) T7)
        (Expr.Evalof (Expr.Evar 74 T3) T3)
        (Expr.Evalof (Expr.Evar 75 T3) T3) T3)
      (C := fun x => x)
      (r1 := Expr.Ebinop BinaryOperation.Olt (Expr.Evalof (Expr.Evar 74 T3) T3)
          (Expr.Evalof (Expr.Evar 75 T3) T3) T7)
      (r2 := Expr.Evalof (Expr.Evar 74 T3) T3)
      (r3 := Expr.Evalof (Expr.Evar 75 T3) T3) (ty := T3)
    · rfl
    · exact hcmp
    · exact hb
    · -- both branches produce `min`
      by_cases hlt : x.1 < x.2
      · have hbtrue : decide (x.1 < x.2) = true := by simp [hlt]
        rw [if_pos hbtrue]
        -- take branch r2 = eval var 74, cast to paren, ret
        apply wp_paren_at (a := Expr.Eparen (Expr.Evalof (Expr.Evar 74 T3) T3) T3 T3)
        · rfl
        · exact harg0
        · rfl
        · csp_ret
          intro m' h1 h2
          dsimp [minSpec]
          rw [if_pos hlt]
          exact ⟨rfl, rfl⟩
      · have hbfalse : decide (x.1 < x.2) = false := by simp [hlt]
        rw [if_neg (by simp [hbfalse])]
        apply wp_paren_at (a := Expr.Eparen (Expr.Evalof (Expr.Evar 75 T3) T3) T3 T3)
        · rfl
        · exact harg1
        · rfl
        · csp_ret
          intro m' h1 h2
          dsimp [minSpec]
          rw [if_neg hlt]
          exact ⟨rfl, rfl⟩

theorem min_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_min_ul)
      (minSpec.full (globalenvC p) (CFundef.Internal fn_min_ul)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (min_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem min_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "min_ul" minSpec.Pre minSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (min_specOK S hS)

theorem min_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "min_ul" minSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (min_specOK S hS)

end Klean.MinUl
