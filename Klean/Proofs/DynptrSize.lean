import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import Klean.Testing.DynptrSizeSrc
import Klean.Testing.DynptrSizeProg

/-!
WP proof for the unmodified kernel helper extract `c/kernel/dynptr_size.c`
(`bpf_dynptr_check_size` from `kernel/bpf/helpers.c`).

Spec (concrete input `size = 16`, within `DYNPTR_MAX_SIZE = (1 << 24) - 1`):
the function returns 0 (no error).
-/
namespace Klean.DynptrSize

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.DynptrSizeSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.DynptrSize.p

theorem wf : VerifierWF.Wf Klean.Testing.DynptrSizeSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.DynptrSize.p Klean.Testing.DynptrSizeSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.DynptrSize.p Klean.Testing.DynptrSizeSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_dynptr_check_size") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_bpf_dynptr_check_size) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_dynptr_check_size") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_bpf_dynptr_check_size := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

/-- Spec: an in-range `size = 16` returns 0. -/
def smallSpec : Spec.{0} where
  X := Int
  Pre := fun _ args x => InInt x ∧ args = [Val.Vlong (Wrd.repr 64 x)] ∧ x = 16
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vint (Wrd.repr 32 0)

theorem small_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, smallSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_bpf_dynptr_check_size) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (smallSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_bpf_dynptr_check_size) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨hxint, hargs, hx⟩
  dsimp [smallSpec] at x hxint
  subst hx
  subst hargs
  apply wp_entry_loc (f := fn_bpf_dynptr_check_size)
  · show entryCheck (globalenvC p).genvCenv fn_bpf_dynptr_check_size = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_bpf_dynptr_check_size = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_bpf_dynptr_check_size
    csp_steps
    have hsc : Cstrategy.Simple
        (Expr.Ebinop BinaryOperation.Ogt (Expr.Evalof (Expr.Evar 20591772 T5) T5)
          (Expr.Eval (Val.Vint (Wrd.repr 32 16777215)) T2) T7) = true := by decide
    apply wp_condition_at (C := fun x => x)
      (r1 := Expr.Ebinop BinaryOperation.Ogt (Expr.Evalof (Expr.Evar 20591772 T5) T5)
        (Expr.Eval (Val.Vint (Wrd.repr 32 16777215)) T2) T7)
      (r2 := Expr.Eunop UnaryOperation.Oneg (Expr.Eval (Val.Vint (Wrd.repr 32 7)) T7) T7)
      (r3 := Expr.Eval (Val.Vint (Wrd.repr 32 0)) T7) (ty := T7) (b := false)
    · simp [Exec.findRedex, hsc]
    · csp_eval
      all_goals decide
    · have hbv : boolVal (Val.ofBool false) T7 m₂ = some false :=
        boolVal_ofBool false Signedness.Signed noattr m₂
      exact hbv
    apply wp_paren_at (C := fun x => x)
      (r := Expr.Eval (Val.Vint (Wrd.repr 32 0)) T7) (tycast := T7) (ty := T7)
      (v1 := Val.Vint (Wrd.repr 32 0)) (v := Val.Vint (Wrd.repr 32 0))
    · show Exec.findRedex .RV (Expr.Eparen (Expr.Eval (Val.Vint (Wrd.repr 32 0)) T7) T7 T7) =
        some ((fun x => x), _)
      simp [Exec.findRedex, Cstrategy.Simple]
    · exact ev_val _ _
    · rfl
    csp_ret
    intro m' h1 h2
    dsimp [smallSpec]
    exact ⟨rfl, rfl⟩

theorem small_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_bpf_dynptr_check_size)
      (smallSpec.full (globalenvC p) (CFundef.Internal fn_bpf_dynptr_check_size)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (small_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem small_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "bpf_dynptr_check_size" smallSpec.Pre smallSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (small_specOK S hS)

theorem small_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "bpf_dynptr_check_size" smallSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (small_specOK S hS)

end Klean.DynptrSize
