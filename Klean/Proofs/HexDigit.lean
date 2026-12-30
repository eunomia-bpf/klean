import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import Klean.Testing.HexSrc
import Klean.Testing.HexProg

/-!
WP proof for the standalone non-kernel C example `c/lib/hex.c`:
`hex_digit(c)` parses one hexadecimal digit (0..15) and returns `0xffffffff`
for non-digits. This validates `klean` on a small library independent of the
Linux kernel.

Spec: `c = 55` (`'7'`) returns `7`.
-/
namespace Klean.HexDigit

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.HexSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.Hex.p

theorem wf : VerifierWF.Wf Klean.Testing.HexSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.Hex.p Klean.Testing.HexSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.Hex.p Klean.Testing.HexSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "hex_digit") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_hex_digit) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "hex_digit") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_hex_digit := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

theorem frame_mem (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (hL : Loc (globalenvC p) fn_hex_digit e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k pr hP hv => h.perm b o k pr ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩

theorem cast_id_u (m : Mem) (v : Wrd 32) :
    semCast (Val.Vint v) T2 T7 m = some (Val.Vint v) := by
  unfold semCast classifyCast
  simp only [T2, T7, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  simp [h1, castIntInt]

theorem cast_id_s (m : Mem) (v : Wrd 32) :
    semCast (Val.Vint v) T7 T7 m = some (Val.Vint v) := by
  unfold semCast classifyCast
  simp only [T2, T7, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  simp [h1, castIntInt]

theorem cmp_op (op : BinaryOperation) (c : Comparison) (m : Mem) (a b : Wrd 32) :
    op = BinaryOperation.Oge → c = Comparison.Cge →
    semBinaryOperation (globalenvC p).genvCenv op (Val.Vint a) T2 (Val.Vint b) T7 m =
      some (Val.ofBool (Wrd.cmpu c a b)) := by
  intro hop hc'
  subst hop; subst hc'
  unfold semBinaryOperation
  unfold semCmp
  have hc : classifyCmp T2 T7 = CmpCase.default := rfl
  rw [hc]
  unfold semBinarith
  simp only [classifyBinarith, binarithType, cast_id_u, cast_id_s]
  rfl

theorem cmp_le (m : Mem) (a b : Wrd 32) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Ole
      (Val.Vint a) T2 (Val.Vint b) T7 m =
      some (Val.ofBool (Wrd.cmpu Comparison.Cle a b)) := by
  unfold semBinaryOperation
  unfold semCmp
  have hc : classifyCmp T2 T7 = CmpCase.default := rfl
  rw [hc]
  unfold semBinarith
  simp only [classifyBinarith, binarithType, cast_id_u, cast_id_s]
  rfl

theorem cmp_ge (m : Mem) (a b : Wrd 32) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oge
      (Val.Vint a) T2 (Val.Vint b) T7 m =
      some (Val.ofBool (Wrd.cmpu Comparison.Cge a b)) := by
  have hc : classifyCmp T2 T7 = CmpCase.default := rfl
  unfold semBinaryOperation
  unfold semCmp
  rw [hc]
  unfold semBinarith
  simp only [classifyBinarith, binarithType, cast_id_u, cast_id_s]
  rfl

/-- `'7'` (55) is in the decimal-digit range. -/
theorem ge48 (m : Mem) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oge
      (Val.Vint (Wrd.repr 32 55)) T2 (Val.Vint (Wrd.repr 32 48)) T7 m =
      some (Val.ofBool true) := by
  have h := cmp_ge m (Wrd.repr 32 55) (Wrd.repr 32 48)
  have hv : Wrd.cmpu Comparison.Cge (Wrd.repr 32 55) (Wrd.repr 32 48) = true := by decide
  simp only [h, hv]

theorem le57 (m : Mem) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Ole
      (Val.Vint (Wrd.repr 32 55)) T2 (Val.Vint (Wrd.repr 32 57)) T7 m =
      some (Val.ofBool true) := by
  have h := cmp_le m (Wrd.repr 32 55) (Wrd.repr 32 57)
  have hv : Wrd.cmpu Comparison.Cle (Wrd.repr 32 55) (Wrd.repr 32 57) = true := by decide
  simp only [h, hv]

theorem sub7 (m : Mem) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Osub
      (Val.Vint (Wrd.repr 32 55)) T2 (Val.Vint (Wrd.repr 32 48)) T7 m =
      some (Val.Vint (Wrd.repr 32 7)) := by
  unfold semBinaryOperation
  have hc : classifySub T2 T7 = SubCase.default := rfl
  unfold semSub
  rw [hc]
  have hb : classifyBinarith T2 T7 = BinarithCase.i Signedness.Unsigned := rfl
  unfold semBinarith
  rw [hb]
  have h1 : semCast (Val.Vint (Wrd.repr 32 55)) T2
      (binarithType (BinarithCase.i Signedness.Unsigned)) m =
      some (Val.Vint (Wrd.repr 32 55)) := cast_id_u m _
  have h2 : semCast (Val.Vint (Wrd.repr 32 48)) T7
      (binarithType (BinarithCase.i Signedness.Unsigned)) m =
      some (Val.Vint (Wrd.repr 32 48)) := cast_id_s m _
  simp only [h1, h2]
  have hv : Wrd.sub (Wrd.repr 32 55) (Wrd.repr 32 48) = Wrd.repr 32 7 := by decide
  rw [show (Wrd.repr 32 55).sub (Wrd.repr 32 48) =
      Wrd.sub (Wrd.repr 32 55) (Wrd.repr 32 48) from rfl, hv]

/-- Spec: `hex_digit(55)` (`'7'`) returns `7`. -/
def decSpec : Spec.{0} where
  X := Int
  Pre := fun _ args _ => args = [Val.Vint (Wrd.repr 32 55)]
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vint (Wrd.repr 32 7)

theorem dec_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, decSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_hex_digit) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (decSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_hex_digit) args .Kstop m) := by
  intro m args x hpre hflat n
  have hargs : args = [Val.Vint (Wrd.repr 32 55)] := hpre
  subst hargs
  apply wp_entry_loc (f := fn_hex_digit)
  · show entryCheck (globalenvC p).genvCenv fn_hex_digit = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_hex_digit = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_hex_digit
    have hget : e.get 76 = some (m.nextblock + 0, T2) := by
      have h := hL.get (x := 76) (ty := T2) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_hex_digit 76 = 0 := by rfl
      simpa [hidx] using h
    have hvs : (entryVals fn_hex_digit [Val.Vint (Wrd.repr 32 55)])[0]? =
        some (some (Val.Vint (Wrd.repr 32 55))) := by rfl
    have harg : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 76 T2) T2) (Val.Vint (Wrd.repr 32 55)) :=
      ev_frame hL.frame hget (by decide) (by rfl) (by rfl) (by rfl) hvs
    csp_steps
    have hgeE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oge (.Evalof (.Evar 76 T2) T2)
          (.Eval (Val.Vint (Wrd.repr 32 48)) T7) T7)
        (Val.ofBool true) :=
      ev_binop harg (ev_val _ _) (ge48 m₂)
    have hseq : Exec.findRedex .RV
        ((Expr.Ebinop BinaryOperation.Oge ((Expr.Evar 76 T2).Evalof T2)
              (Expr.Eval (Val.Vint (Wrd.repr 32 48)) T7) T7).Eseqand
          (Expr.Ebinop BinaryOperation.Ole ((Expr.Evar 76 T2).Evalof T2)
            (Expr.Eval (Val.Vint (Wrd.repr 32 57)) T7) T7) T7) =
        some ((fun x => x),
          ((Expr.Ebinop BinaryOperation.Oge ((Expr.Evar 76 T2).Evalof T2)
              (Expr.Eval (Val.Vint (Wrd.repr 32 48)) T7) T7).Eseqand
            (Expr.Ebinop BinaryOperation.Ole ((Expr.Evar 76 T2).Evalof T2)
              (Expr.Eval (Val.Vint (Wrd.repr 32 57)) T7) T7) T7)) := rfl
    apply wp_seqand_at (C := fun x => x)
      (r1 := Expr.Ebinop BinaryOperation.Oge (.Evalof (.Evar 76 T2) T2)
        (.Eval (Val.Vint (Wrd.repr 32 48)) T7) T7)
      (r2 := Expr.Ebinop BinaryOperation.Ole (.Evalof (.Evar 76 T2) T2)
        (.Eval (Val.Vint (Wrd.repr 32 57)) T7) T7)
      (ty := T7) (v := Val.ofBool true) (b := true)
    · exact hseq
    · exact hgeE
    · exact boolVal_ofBool true Signedness.Signed noattr m₂
    · simp only [if_true]
      have hleE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
          (Expr.Ebinop BinaryOperation.Ole (.Evalof (.Evar 76 T2) T2)
            (.Eval (Val.Vint (Wrd.repr 32 57)) T7) T7)
          (Val.ofBool true) :=
        ev_binop harg (ev_val _ _) (le57 m₂)
      apply wp_paren_at (C := fun x => x)
        (r := Expr.Ebinop BinaryOperation.Ole (.Evalof (.Evar 76 T2) T2)
          (.Eval (Val.Vint (Wrd.repr 32 57)) T7) T7)
        (tycast := typeBool) (ty := T7)
        (v1 := Val.ofBool true) (v := Val.ofBool true)
      · rfl
      · exact hleE
      · rfl
      apply wp_val_if (v := Val.ofBool true) (ty := T7) (b := true)
        (boolVal_ofBool true Signedness.Signed noattr m₂)
      · intro hb
        apply wp_det det_return_some
        have hsubE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
            (Expr.Ebinop BinaryOperation.Osub (.Evalof (.Evar 76 T2) T2)
              (.Eval (Val.Vint (Wrd.repr 32 48)) T7) T2)
            (Val.Vint (Wrd.repr 32 7)) :=
          ev_binop harg (ev_val _ _) (sub7 m₂)
        apply wp_simple (r := Expr.Ebinop BinaryOperation.Osub (.Evalof (.Evar 76 T2) T2)
            (.Eval (Val.Vint (Wrd.repr 32 48)) T7) T2) (v := Val.Vint (Wrd.repr 32 7))
        · rfl
        · intro _ _ h; cases h
        · exact hsubE
        csp_ret
        intro m' h1 h2
        exact ⟨rfl, rfl⟩
      · intro hb; cases hb

theorem dec_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_hex_digit)
      (decSpec.full (globalenvC p) (CFundef.Internal fn_hex_digit)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (dec_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem dec_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "hex_digit" decSpec.Pre decSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (dec_specOK S hS)

theorem dec_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "hex_digit" decSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (dec_specOK S hS)

end Klean.HexDigit
