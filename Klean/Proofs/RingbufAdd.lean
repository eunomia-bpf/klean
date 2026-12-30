import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Testing.RingbufAddSrc
import Klean.Testing.RingbufAddProg

/-!
WP proof for the unmodified kernel strip `c/kernel/ringbuf_add.c`: the size
checks of `__bpf_ringbuf_reserve` in `kernel/bpf/ringbuf.c`
(`RINGBUF_MAX_RECORD_SZ = UINT_MAX / 4`, rounded record length
`round_up(size + BPF_RINGBUF_HDR_SZ, 8)`, compare with `rb->mask + 1` as a
32-bit value). Returns 1 when the record is rejected, 0 when it fits.

Spec (concrete `mask = 15`, `size = 8`): 8 + 8 = 16 fits, returns 0.
-/
namespace Klean.RingbufAdd

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.RingbufAddSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.RingbufAdd.p

theorem wf : VerifierWF.Wf Klean.Testing.RingbufAddSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.RingbufAdd.p Klean.Testing.RingbufAddSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.RingbufAdd.p Klean.Testing.RingbufAddSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ringbuf_add_record_sz") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_ringbuf_add_record_sz) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ringbuf_add_record_sz") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_ringbuf_add_record_sz := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

/-- Composite environment of the extract: one struct (mask, overwrite_mode). -/
theorem p_ce : p.progCompEnv = PTree.set 91624399013057984075
    { coSu := StructOrUnion.Struct,
      coMembers := [Member.Member_plain 22135446 T0,
        Member.Member_plain 23637241619428918858409944 T1],
      coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 } PTree.empty := by
  unfold p Klean.Testing.RingbufAdd.p Klean.Testing.RingbufAddSrc.types
  rfl

theorem co_ok : (globalenvC p).genvCenv.get 91624399013057984075 = some
    { coSu := StructOrUnion.Struct,
      coMembers := [Member.Member_plain 22135446 T0,
        Member.Member_plain 23637241619428918858409944 T1],
      coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 } := by
  show p.progCompEnv.get _ = _
  rw [p_ce]
  simp [PTree.get_set_same]

theorem field_mask_off : fieldOffset (globalenvC p).genvCenv 22135446
    [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1] =
    .OK (0, Bitfield.Full) := by rfl

theorem ptrofs_add_zero (ofs : Ptrofs) : Ptrofs.add ofs (Ptrofs.repr 0) = ofs := by
  rw [show Ptrofs.repr 0 = 0#64 from rfl]
  simp [Ptrofs.add, Wrd.add]

theorem frame_mem (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (hL : Loc (globalenvC p) fn_ringbuf_add_record_sz e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k pr hP hv => h.perm b o k pr ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩

theorem arg_ptr_eval (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (b : Block) (ofs : Ptrofs)
    (hL : Loc (globalenvC p) fn_ringbuf_add_record_sz e m (fun _ _ => False) m₂ vs)
    (hvs : vs[0]? = some (some (Val.Vptr b ofs))) :
    Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (.Evalof (.Evar 4827 T15) T15) (Val.Vptr b ofs) := by
  have hj : idx fn_ringbuf_add_record_sz 4827 < (decls fn_ringbuf_add_record_sz).length := by decide
  have hx : (decls fn_ringbuf_add_record_sz)[idx fn_ringbuf_add_record_sz 4827].1 = 4827 := by rfl
  have ht : (decls fn_ringbuf_add_record_sz)[idx fn_ringbuf_add_record_sz 4827].2 = T15 := by rfl
  have hget : e.get 4827 = some (m.nextblock + 0, T15) := by
    have := hL.get hj hx ht
    have hidx : idx fn_ringbuf_add_record_sz 4827 = 0 := by rfl
    simpa [hidx] using this
  exact ev_frame (e := e) (f := fn_ringbuf_add_record_sz) (m := m₂) (nb := m.nextblock)
    (vs := vs) (x := 4827) (ty := T15) (j := 0) (chunk := MemoryChunk.Mptr)
    (v := Val.Vptr b ofs)
    hL.frame hget (by decide) (by rfl) (by rfl) (by rfl) (by simpa using hvs)

theorem field_mask_eval (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (b : Block) (ofs : Ptrofs) (v : Val)
    (hL : Loc (globalenvC p) fn_ringbuf_add_record_sz e m (fun _ _ => False) m₂ vs)
    (hvs : vs[0]? = some (some (Val.Vptr b ofs)))
    (hv : Mem.load .Mint64 m₂ b (Ptrofs.unsigned ofs) = some v) :
    Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
        22135446 T0) T0) v := by
  have h1 := arg_ptr_eval e m m₂ vs b ofs hL hvs
  have hd : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) (Val.Vptr b ofs) := by
    apply ev_copy
    · apply lv_deref; exact h1
    · rfl
    · rfl
    · rfl
  have hl1 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
      (.Efield (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) 22135446 T0) b
      (Ptrofs.add ofs (Ptrofs.repr 0)) .Full := by
    apply lv_field
    · exact hd
    · rfl
    · exact co_ok
    · exact field_mask_off
  rw [ptrofs_add_zero] at hl1
  exact ev_load hl1 rfl rfl rfl (by simpa [Mem.loadv] using hv)

/-- Spec: `mask = 15`, `size = 8`; rounded length 16 fits 16, returns 0. -/
def fitSpec : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 8)] ∧ b < m.nextblock ∧
      Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some (Val.Vlong 15)
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vint (Wrd.repr 32 0)

theorem fit_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, fitSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_ringbuf_add_record_sz) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (fitSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_ringbuf_add_record_sz) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hmask⟩
  subst hargs
  apply wp_entry_loc (f := fn_ringbuf_add_record_sz)
  · show entryCheck (globalenvC p).genvCenv fn_ringbuf_add_record_sz = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_ringbuf_add_record_sz = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_ringbuf_add_record_sz
    have hu := frame_mem e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hm₂ : Mem.load .Mint64 m₂ b (Ptrofs.unsigned ofs) = some (Val.Vlong 15) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hmask
    have hvs0 : (entryVals fn_ringbuf_add_record_sz [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 8)])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have hmE := field_mask_eval e m m₂ _ b ofs (Val.Vlong 15) hL hvs0 hm₂
    csp_steps
    csp_simple
    apply wp_val_if (boolVal_ofBool _ _ _ _)
    · intro hlt
      have hval : ((Wrd.repr 32 4294967295).divu (Wrd.repr 32 4)).ltu (Wrd.repr 32 8) = false := by
        decide
      rw [hval] at hlt
      cases hlt
    · intro hnf
      csp_steps
      csp_set
      intro m1 hL1
      apply wp_det det_val_do
      apply wp_det det_skip_seq
      apply wp_det det_seq
      apply wp_det det_do
      have hu1 := frame_mem e m m1 _ hL1
      have hm1 : Mem.load .Mint64 m1 b (Ptrofs.unsigned ofs) = some (Val.Vlong 15) :=
        Mem.load_unchangedOn hu1 hbval (fun o _ _ => by omega) hmask
      have hvs0_1 : (entryVals fn_ringbuf_add_record_sz [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 8)])[0]? =
          some (some (Val.Vptr b ofs)) := by rfl
      have hmE1 := field_mask_eval e m m1 _ b ofs (Val.Vlong 15) hL1 hvs0_1 hm1
      csp_set
      intro m2 hL2
      apply wp_det det_val_do
      apply wp_det det_skip_seq
      -- second condition: len (16) > total (16) is false
      apply wp_det det_seq
      apply wp_det det_if
      have hget_len2 : e.get 357269 = some (m.nextblock + 2, T4) := by
        have h := hL2.get (x := 357269) (ty := T4) (by decide) (by rfl) (by rfl)
        change e.get 357269 = some (m.nextblock + 2, T4) at h
        exact h
      have hget_tot : e.get 1428805149 = some (m.nextblock + 3, T4) := by
        have h := hL2.get (x := 1428805149) (ty := T4) (by decide) (by rfl) (by rfl)
        change e.get 1428805149 = some (m.nextblock + 3, T4) at h
        exact h
      have hl4 : (entryVals fn_ringbuf_add_record_sz
          [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 8)]).length = 4 := by
        simp only [entryVals, fn_ringbuf_add_record_sz]
        rfl
      have hvs : ((((entryVals fn_ringbuf_add_record_sz
          [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 8)]).set (idx fn_ringbuf_add_record_sz 357269)
          (some (Val.loadResult MemoryChunk.Mint32 (Val.Vint (Wrd.repr 32 16))))).set
          (idx fn_ringbuf_add_record_sz 1428805149)
          (some (Val.loadResult MemoryChunk.Mint32 (Val.Vint (Wrd.repr 32 16)))))) =
          [some (Val.Vptr b ofs), some (Val.Vint (Wrd.repr 32 8)),
            some (Val.Vint (Wrd.repr 32 16)), some (Val.Vint (Wrd.repr 32 16))] := by
        rw [show idx fn_ringbuf_add_record_sz 357269 = 2 from rfl,
            show idx fn_ringbuf_add_record_sz 1428805149 = 3 from rfl]
        have hl : (entryVals fn_ringbuf_add_record_sz
            [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 8)]) =
            [some (Val.Vptr b ofs), some (Val.Vint (Wrd.repr 32 8)), none, none] := by
          simp only [entryVals, fn_ringbuf_add_record_sz]
          rfl
        rw [hl]
        rfl
      have hbase : (entryVals fn_ringbuf_add_record_sz
          [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 8)]) =
          [some (Val.Vptr b ofs), some (Val.Vint (Wrd.repr 32 8)), none, none] := by
        simp only [entryVals, fn_ringbuf_add_record_sz]
        rfl
      have hv_len : ((((entryVals fn_ringbuf_add_record_sz
          [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 8)]).set (idx fn_ringbuf_add_record_sz 357269)
          (some (Val.loadResult MemoryChunk.Mint32 (Val.Vint (Wrd.repr 32 16))))).set
          (idx fn_ringbuf_add_record_sz 1428805149)
          (some (Val.loadResult MemoryChunk.Mint32 (Val.Vint (Wrd.repr 32 16))))))[idx fn_ringbuf_add_record_sz 357269]? =
          some (some (Val.Vint (Wrd.repr 32 16))) := by
        rw [show idx fn_ringbuf_add_record_sz 357269 = 2 from rfl,
            show idx fn_ringbuf_add_record_sz 1428805149 = 3 from rfl]
        rw [hbase]
        rfl
      have hv_tot : ((((entryVals fn_ringbuf_add_record_sz
          [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 8)]).set (idx fn_ringbuf_add_record_sz 357269)
          (some (Val.loadResult MemoryChunk.Mint32 (Val.Vint (Wrd.repr 32 16))))).set
          (idx fn_ringbuf_add_record_sz 1428805149)
          (some (Val.loadResult MemoryChunk.Mint32 (Val.Vint (Wrd.repr 32 16))))))[idx fn_ringbuf_add_record_sz 1428805149]? =
          some (some (Val.Vint (Wrd.repr 32 16))) := by
        rw [show idx fn_ringbuf_add_record_sz 357269 = 2 from rfl,
            show idx fn_ringbuf_add_record_sz 1428805149 = 3 from rfl]
        rw [hbase]
        rfl
      have hlenE2 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Evar 357269 T4) T4) (Val.Vint (Wrd.repr 32 16)) :=
        ev_frame hL2.frame hget_len2 (by decide) (by rfl) (by rfl) (by rfl) hv_len
      have htotE2 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Evar 1428805149 T4) T4) (Val.Vint (Wrd.repr 32 16)) :=
        ev_frame hL2.frame hget_tot (by decide) (by rfl) (by rfl) (by rfl) hv_tot
      have hop : semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Ogt
          (Val.Vint (Wrd.repr 32 16)) T4 (Val.Vint (Wrd.repr 32 16)) T4 m2 =
          some (Val.ofBool false) := by
        simp only [semBinaryOperation, semCmp, classifyCmp, typeconv, semBinarith, Wrd.cmpu]
        rfl
      have hcmp : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (Expr.Ebinop BinaryOperation.Ogt (.Evalof (.Evar 357269 T4) T4)
            (.Evalof (.Evar 1428805149 T4) T4) T1)
          (Val.ofBool false) :=
        ev_binop hlenE2 htotE2 hop
      apply wp_simple (r := Expr.Ebinop BinaryOperation.Ogt (.Evalof (.Evar 357269 T4) T4)
        (.Evalof (.Evar 1428805149 T4) T4) T1) (v := Val.ofBool false)
      · rfl
      · intro _ _ h; cases h
      · exact hcmp
      apply wp_val_if (v := Val.ofBool false) (ty := T1) (b := false)
        (boolVal_ofBool false Signedness.Signed noattr m2)
      · intro hb; cases hb
      · intro hb
        csp_steps
        csp_ret
        intro m' h1 h2
        exact ⟨rfl, rfl⟩

theorem fit_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_ringbuf_add_record_sz)
      (fitSpec.full (globalenvC p) (CFundef.Internal fn_ringbuf_add_record_sz)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (fit_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem fit_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "ringbuf_add_record_sz" fitSpec.Pre fitSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (fit_specOK S hS)

theorem fit_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "ringbuf_add_record_sz" fitSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (fit_specOK S hS)

end Klean.RingbufAdd
