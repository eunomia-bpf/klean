import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Testing.RingbufPgOffSrc
import Klean.Testing.RingbufPgOffProg

/-!
WP proof for the unmodified kernel helper extract `c/kernel/ringbuf_pg_off.c`
(`bpf_ringbuf_rec_pg_off` from `kernel/bpf/ringbuf.c`): page offset
`((hdr - rb) >> PAGE_SHIFT)` of a record header relative to the ring buffer.

Spec: `hdr = rb + 8192` yields page offset `2`.
-/
namespace Klean.RingbufPgOff

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.RingbufPgOffSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.RingbufPgOff.p

theorem wf : VerifierWF.Wf Klean.Testing.RingbufPgOffSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.RingbufPgOff.p Klean.Testing.RingbufPgOffSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.RingbufPgOff.p Klean.Testing.RingbufPgOffSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_ringbuf_rec_pg_off") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_bpf_ringbuf_rec_pg_off) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_ringbuf_rec_pg_off") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_bpf_ringbuf_rec_pg_off := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

theorem ptrofs_sub_add (ofs : Ptrofs) :
    Ptrofs.sub (Ptrofs.add ofs (Ptrofs.repr 8192)) ofs = Ptrofs.repr 8192 := by
  simp only [Ptrofs.sub, Ptrofs.add, Ptrofs.repr, Wrd.sub, Wrd.add, Wrd.repr]
  bv_omega

theorem tdiv_one (n : Int) : Int.tdiv n 1 = n := by
  match n with
  | Int.ofNat m => rw [Int.tdiv.eq_def]; simp
  | Int.negSucc m => rw [Int.tdiv.eq_def]; simp; omega

theorem pgoff_sub (cenv : CompositeEnv) (b : Block) (ofs : Ptrofs) (m : Mem) :
    semSub cenv (Val.Vptr b (Ptrofs.add ofs (Ptrofs.repr 8192))) T9
      (Val.Vptr b ofs) T9 m =
    some (Val.Vlong (Wrd.repr 64 8192)) := by
  unfold semSub classifySub
  simp only [typeconv, T9, T8, CType.removeAttributes, CType.changeAttributes,
    noattr, Archi.ptr64]
  rw [show (b == b) = true from by simp]
  simp only [Bool.true_and, ite_true]
  have hsz : sizeof cenv (CType.Tint Intsize.I8 Signedness.Signed { attrVolatile := false, attrAlignas := none }) = 1 := rfl
  have hcond : (decide (0 < (1 : Int)) && decide ((1 : Int) ≤ Ptrofs.maxSigned)) = true := by decide
  simp only [hsz, hcond, ite_true]
  simp only [Ptrofs.toInt64, Ptrofs.unsigned, Ptrofs.sub, Ptrofs.add, Ptrofs.repr]
  have hsub : (Wrd.add ofs (Wrd.repr 64 8192)).sub ofs = Wrd.repr 64 8192 := by
    simp only [Wrd.sub, Wrd.add, Wrd.repr]; bv_omega
  have hdiv : Wrd.divs (Wrd.repr 64 8192) (Wrd.repr 64 1) = Wrd.repr 64 8192 := by
    unfold Wrd.divs zquot
    rw [show Wrd.signed (Wrd.repr 64 1) = 1 from by decide]
    rw [show Wrd.signed (Wrd.repr 64 8192) = 8192 from by decide]
    rw [tdiv_one]
  rw [hsub, hdiv]
  simp only [Ptrofs.toInt64, Ptrofs.unsigned, Wrd.repr]
  rfl

theorem pgoff_shr (cenv : CompositeEnv) (m : Mem) :
    semBinaryOperation cenv BinaryOperation.Oshr
      (Val.Vlong (Wrd.repr 64 8192)) T6 (Val.Vint (Wrd.repr 32 12)) T1 m =
      some (Val.Vlong (Wrd.repr 64 2)) := by
  unfold semBinaryOperation semShr semShift
  simp only [classifyShift, typeconv, T6, T1, T8, CType.removeAttributes,
    CType.changeAttributes, noattr]
  have hlt : Wrd.ltu (Wrd.repr 32 12) (Wrd.repr 32 64) = true := by decide
  simp only [hlt, ite_true]
  rw [show Wrd.shr (Wrd.repr 64 8192) (Wrd.repr 64 (Wrd.repr 32 12).unsigned) =
      Wrd.repr 64 2 from by decide]

theorem cast_ptr3 (b : Block) (m : Mem) :
    semCast (Val.Vptr b (Ptrofs.repr 8192)) T3 T9 m =
      some (Val.Vptr b (Ptrofs.repr 8192)) := by
  unfold semCast classifyCast
  simp only [T3, T9, T8, T0, typeconv, CType.removeAttributes, CType.changeAttributes,
    noattr, Archi.ptr64]

theorem cast_ptr15 (b : Block) (m : Mem) :
    semCast (Val.Vptr b Ptrofs.zero) T15 T9 m = some (Val.Vptr b Ptrofs.zero) := by
  unfold semCast classifyCast
  simp only [T15, T14, T9, T8, T3, T0, typeconv, CType.removeAttributes,
    CType.changeAttributes, noattr, Archi.ptr64]

/-- Spec: a record header `8192` bytes after the ring buffer has page offset 2. -/
def pgOffSpec : Spec.{0} where
  X := Int
  Pre := fun _ args _ =>
    ∃ b, args = [Val.Vptr b Ptrofs.zero, Val.Vptr b (Ptrofs.repr 8192)]
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vlong (Wrd.repr 64 2)

theorem pgOff_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, pgOffSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_bpf_ringbuf_rec_pg_off) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (pgOffSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_bpf_ringbuf_rec_pg_off) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, hargs⟩
  subst hargs
  apply wp_entry_loc (f := fn_bpf_ringbuf_rec_pg_off)
  · show entryCheck (globalenvC p).genvCenv fn_bpf_ringbuf_rec_pg_off = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_bpf_ringbuf_rec_pg_off = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_bpf_ringbuf_rec_pg_off
    have hget0 : e.get 4827 = some (m.nextblock + 0, T15) := by
      have h := hL.get (x := 4827) (ty := T15) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_bpf_ringbuf_rec_pg_off 4827 = 0 := by rfl
      simpa [hidx] using h
    have hget1 : e.get 373585 = some (m.nextblock + 1, T3) := by
      have h := hL.get (x := 373585) (ty := T3) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_bpf_ringbuf_rec_pg_off 373585 = 1 := by rfl
      simpa [hidx] using h
    have hvs0 : (entryVals fn_bpf_ringbuf_rec_pg_off
        [Val.Vptr b Ptrofs.zero, Val.Vptr b (Ptrofs.repr 8192)])[0]? =
        some (some (Val.Vptr b Ptrofs.zero)) := by rfl
    have hvs1 : (entryVals fn_bpf_ringbuf_rec_pg_off
        [Val.Vptr b Ptrofs.zero, Val.Vptr b (Ptrofs.repr 8192)])[1]? =
        some (some (Val.Vptr b (Ptrofs.repr 8192))) := by rfl
    have hrb := ev_frame hL.frame hget0 (by decide) (by rfl) (by rfl) (by rfl) hvs0
    have hhdr := ev_frame hL.frame hget1 (by decide) (by rfl) (by rfl) (by rfl) hvs1
    have hcast15 := cast_ptr15 b m₂
    have hcast3 := cast_ptr3 b m₂
    have hecast_rb : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Ecast (.Evalof (.Evar 4827 T15) T15) T9) (Val.Vptr b Ptrofs.zero) := ev_cast hrb hcast15
    have hecast_hdr : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Ecast (.Evalof (.Evar 373585 T3) T3) T9) (Val.Vptr b (Ptrofs.repr 8192)) := ev_cast hhdr hcast3
    have hsubOp := pgoff_sub (globalenvC p).genvCenv b Ptrofs.zero m₂
    have hesub : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Osub
          (.Ecast (.Evalof (.Evar 373585 T3) T3) T9)
          (.Ecast (.Evalof (.Evar 4827 T15) T15) T9) T6)
        (Val.Vlong (Wrd.repr 64 8192)) :=
      ev_binop (op := BinaryOperation.Osub) hecast_hdr hecast_rb hsubOp
    have hshrOp := pgoff_shr (globalenvC p).genvCenv m₂
    have heshr : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oshr
          (Expr.Ebinop BinaryOperation.Osub
            (.Ecast (.Evalof (.Evar 373585 T3) T3) T9)
            (.Ecast (.Evalof (.Evar 4827 T15) T15) T9) T6)
          (Expr.Eval (Val.Vint (Wrd.repr 32 12)) T1) T6)
        (Val.Vlong (Wrd.repr 64 2)) :=
      ev_binop (op := BinaryOperation.Oshr) (ty := T6) hesub (ev_val _ _) hshrOp
    csp_steps
    csp_simple
    csp_ret
    intro m' h1 h2
    exact ⟨rfl, rfl⟩

theorem pgOff_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_bpf_ringbuf_rec_pg_off)
      (pgOffSpec.full (globalenvC p) (CFundef.Internal fn_bpf_ringbuf_rec_pg_off)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (pgOff_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem pgOff_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "bpf_ringbuf_rec_pg_off" pgOffSpec.Pre pgOffSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (pgOff_specOK S hS)

theorem pgOff_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "bpf_ringbuf_rec_pg_off" pgOffSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (pgOff_specOK S hS)

end Klean.RingbufPgOff
