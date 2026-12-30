import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.WP.Ints
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Testing.RingbufAvailSrc
import Klean.Testing.RingbufAvailProg
namespace Klean.RingbufAvail
open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.RingbufAvailSrc

set_option maxRecDepth 200000
set_option maxHeartbeats 400000

abbrev p : CsyntaxProgram := Klean.Testing.RingbufAvail.p

theorem wf : VerifierWF.Wf Klean.Testing.RingbufAvailSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.RingbufAvail.p Klean.Testing.RingbufAvailSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.RingbufAvail.p Klean.Testing.RingbufAvailSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ringbuf_avail_data_sz") = some 58 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 58 =
    some (CFundef.Internal fn_ringbuf_avail_data_sz) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ringbuf_avail_data_sz") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_ringbuf_avail_data_sz := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

def co1 : Composite :=
  { coSu := StructOrUnion.Struct,
    coMembers := [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1,
      Member.Member_plain 6816539866380433978892 T0, Member.Member_plain 6816539866369692632793 T0,
      Member.Member_plain 436258547854865744062424 T0],
    coAttr := noattr, coSizeof := 40, coAlignof := 8, coRank := 0 }
theorem pce : p.progCompEnv = PTree.set 91624399013057984075 co1 PTree.empty := by
  unfold p Klean.Testing.RingbufAvail.p Klean.Testing.RingbufAvailSrc.types
  rfl
theorem co_ok : (globalenvC p).genvCenv.get 91624399013057984075 = some co1 := by
  show p.progCompEnv.get _ = _
  rw [pce]
  simp [PTree.get_set_same]
theorem off_ov : fieldOffset (globalenvC p).genvCenv 23637241619428918858409944
    [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1,
      Member.Member_plain 6816539866380433978892 T0, Member.Member_plain 6816539866369692632793 T0,
      Member.Member_plain 436258547854865744062424 T0] = .OK (8, Bitfield.Full) := by rfl
theorem off_cons : fieldOffset (globalenvC p).genvCenv 6816539866380433978892
    [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1,
      Member.Member_plain 6816539866380433978892 T0, Member.Member_plain 6816539866369692632793 T0,
      Member.Member_plain 436258547854865744062424 T0] = .OK (16, Bitfield.Full) := by rfl
theorem off_prod : fieldOffset (globalenvC p).genvCenv 6816539866369692632793
    [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1,
      Member.Member_plain 6816539866380433978892 T0, Member.Member_plain 6816539866369692632793 T0,
      Member.Member_plain 436258547854865744062424 T0] = .OK (24, Bitfield.Full) := by rfl
theorem frame_mem (f : Function) (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (hL : Loc (globalenvC p) f e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k pr hP hv => h.perm b o k pr ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩
theorem arg_ptr_eval (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (b : Block) (ofs : Ptrofs)
    (hL : Loc (globalenvC p) fn_ringbuf_avail_data_sz e m (fun _ _ => False) m₂ vs)
    (hvs : vs[0]? = some (some (Val.Vptr b ofs))) :
    Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (.Evalof (.Evar 4827 T15) T15) (Val.Vptr b ofs) := by
  have hj : idx fn_ringbuf_avail_data_sz 4827 < (decls fn_ringbuf_avail_data_sz).length := by decide
  have hget : e.get 4827 = some (m.nextblock + 0, T15) := by
    have := hL.get (x := 4827) (ty := T15) hj (by rfl) (by rfl)
    have hidx : idx fn_ringbuf_avail_data_sz 4827 = 0 := by rfl
    simpa [hidx] using this
  exact ev_frame (e := e) (f := fn_ringbuf_avail_data_sz) (m := m₂) (nb := m.nextblock)
    (vs := vs) (x := 4827) (ty := T15) (j := 0) (chunk := MemoryChunk.Mptr)
    (v := Val.Vptr b ofs)
    hL.frame hget (by decide) (by rfl) (by rfl) (by rfl) (by simpa using hvs)
def availSpec : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs] ∧ b < m.nextblock ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint 0) ∧
      Mem.load .Mint64 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 16))) =
        some (Val.Vlong 0) ∧
      Mem.load .Mint64 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 24))) =
        some (Val.Vlong 12)
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vlong 12

theorem avail_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, availSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_ringbuf_avail_data_sz) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (availSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_ringbuf_avail_data_sz) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hov, hcons, hprod⟩
  subst hargs
  apply wp_entry_loc (f := fn_ringbuf_avail_data_sz)
  · show entryCheck (globalenvC p).genvCenv fn_ringbuf_avail_data_sz = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_ringbuf_avail_data_sz = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_ringbuf_avail_data_sz
    have hu := frame_mem fn_ringbuf_avail_data_sz e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hov₂ : Mem.load .Mint32 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint 0) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hov
    have hcons₂ : Mem.load .Mint64 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 16))) =
        some (Val.Vlong 0) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hcons
    have hprod₂ : Mem.load .Mint64 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 24))) =
        some (Val.Vlong 12) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hprod
    have hvs0 : (entryVals fn_ringbuf_avail_data_sz [Val.Vptr b ofs])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have harg0 := arg_ptr_eval e m m₂ _ b ofs hL hvs0
    have hd0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg0
      · rfl
      · rfl
      · rfl
    have hlv_of : ∀ (fid : Ident) (ft : CType) (boat : Int)
        (hoff : fieldOffset (globalenvC p).genvCenv fid
          [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1,
            Member.Member_plain 6816539866380433978892 T0, Member.Member_plain 6816539866369692632793 T0,
            Member.Member_plain 436258547854865744062424 T0] = .OK (boat, Bitfield.Full)),
        Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) fid ft) b
          (Ptrofs.add ofs (Ptrofs.repr boat)) .Full := by
      intro fid ft boat hoff
      apply lv_field
      · exact hd0
      · rfl
      · exact co_ok
      · exact hoff
    have hovL := hlv_of 23637241619428918858409944 T1 8 off_ov
    have hconsL := hlv_of 6816539866380433978892 T0 16 off_cons
    have hprodL := hlv_of 6816539866369692632793 T0 24 off_prod
    have hconsE := ev_load hconsL rfl rfl rfl (by simpa [Mem.loadv] using hcons₂)
    have hprodE := ev_load hprodL rfl rfl rfl (by simpa [Mem.loadv] using hprod₂)
    csp_steps
    csp_set
    intro m1 hL1
    have hu1 : Mem.UnchangedOn (fun b _ => b < m.nextblock) m m1 :=
      frame_mem fn_ringbuf_avail_data_sz e m m1 _ hL1
    have hbval1 : Mem.validBlock m b = true := hbval
    have hov1 : Mem.load .Mint32 m1 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint 0) :=
      Mem.load_unchangedOn hu1 hbval1 (fun o _ _ => by omega) hov
    have hprod1 : Mem.load .Mint64 m1 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 24))) =
        some (Val.Vlong 12) :=
      Mem.load_unchangedOn hu1 hbval1 (fun o _ _ => by omega) hprod
    have harg1 := arg_ptr_eval e m m1 _ b ofs hL1 hvs0
    have hd1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg1
      · rfl
      · rfl
      · rfl
    have hlv1 : ∀ (fid : Ident) (ft : CType) (boat : Int)
        (hoff : fieldOffset (globalenvC p).genvCenv fid
          [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1,
            Member.Member_plain 6816539866380433978892 T0, Member.Member_plain 6816539866369692632793 T0,
            Member.Member_plain 436258547854865744062424 T0] = .OK (boat, Bitfield.Full)),
        Cstrategy.EvalSimpleLvalue (globalenvC p) e m1
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) fid ft) b
          (Ptrofs.add ofs (Ptrofs.repr boat)) .Full := by
      intro fid ft boat hoff
      apply lv_field
      · exact hd1
      · rfl
      · exact co_ok
      · exact hoff
    have hovE1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
          23637241619428918858409944 T1) T1) (Val.Vint 0) :=
      ev_load (hlv1 _ _ _ off_ov) rfl rfl rfl (by simpa [Mem.loadv] using hov1)
    have hprodE1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
          6816539866369692632793 T0) T0) (Val.Vlong 12) :=
      ev_load (hlv1 _ _ _ off_prod) rfl rfl rfl (by simpa [Mem.loadv] using hprod1)
    apply wp_det det_val_do
    apply wp_det det_skip_seq
    apply wp_det det_if
    apply wp_simple (r := Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
        23637241619428918858409944 T1) T1) (v := Val.Vint 0)
    · rfl
    · intro _ _ h; cases h
    · exact hovE1
    apply wp_val_if (v := Val.Vint 0) (ty := T1) (b := false)
      (boolVal_int (x := 0) Signedness.Signed noattr m1 ⟨by decide, by decide⟩)
    · intro hb; exfalso; exact absurd hb (by decide)
    · intro hb
      -- else branch: prod_pos = rb->producer_pos; return prod_pos - cons_pos;
      apply wp_det det_seq
      apply wp_det det_do
      csp_set
      intro m2 hL2
      apply wp_det det_val_do
      apply wp_det det_skip_seq
      apply wp_det det_return_some
      -- locals: cons_pos (idx 1) = 0, prod_pos (idx 2) = 12
      have hi1 : idx fn_ringbuf_avail_data_sz 406297437632012 = 1 := by decide
      have hi2 : idx fn_ringbuf_avail_data_sz 406297433704153 = 2 := by decide
      have hgetp : e.get 406297433704153 = some (m.nextblock + 2, T0) := by
        have h := hL2.get (x := 406297433704153) (ty := T0)
          (by decide) (by rfl) (by rfl)
        change e.get 406297433704153 = some (m.nextblock + 2, T0) at h
        exact h
      have hgetc : e.get 406297437632012 = some (m.nextblock + 1, T0) := by
        have h := hL2.get (x := 406297437632012) (ty := T0)
          (by decide) (by rfl) (by rfl)
        change e.get 406297437632012 = some (m.nextblock + 1, T0) at h
        exact h
      have hl4 : (entryVals fn_ringbuf_avail_data_sz [Val.Vptr b ofs]).length = 4 := by
        simp only [entryVals, fn_ringbuf_avail_data_sz]
        rfl
      have hvs2 : (((entryVals fn_ringbuf_avail_data_sz [Val.Vptr b ofs]).set (idx fn_ringbuf_avail_data_sz 406297437632012)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 0)))).set (idx fn_ringbuf_avail_data_sz 406297433704153)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 12))))[2]? = some (some (Val.Vlong 12)) := by
        rw [hi1, hi2]
        rw [List.getElem?_set_self]
        · rfl
        · simp [hl4]
      have hvs1 : (((entryVals fn_ringbuf_avail_data_sz [Val.Vptr b ofs]).set (idx fn_ringbuf_avail_data_sz 406297437632012)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 0)))).set (idx fn_ringbuf_avail_data_sz 406297433704153)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 12))))[1]? = some (some (Val.Vlong 0)) := by
        rw [hi1, hi2]
        simp only [List.getElem?_set]
        simp [hl4]
        rfl
      have harge : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Evar 406297433704153 T0) T0) (Val.Vlong 12) := by
        have hv : (((entryVals fn_ringbuf_avail_data_sz [Val.Vptr b ofs]).set
            (idx fn_ringbuf_avail_data_sz 406297437632012)
            (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 0)))).set
            (idx fn_ringbuf_avail_data_sz 406297433704153)
            (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 12))))[2]? =
            some (some (Val.Vlong 12)) := hvs2
        exact ev_frame hL2.frame hgetp (by decide)
          (show (decls fn_ringbuf_avail_data_sz)[2].2 = T0 from by rfl)
          (by rfl) (by rfl) (by simpa [Val.loadResult, fn_ringbuf_avail_data_sz] using hv)
      have hargc : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Evar 406297437632012 T0) T0) (Val.Vlong 0) := by
        have hv : (((entryVals fn_ringbuf_avail_data_sz [Val.Vptr b ofs]).set
            (idx fn_ringbuf_avail_data_sz 406297437632012)
            (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 0)))).set
            (idx fn_ringbuf_avail_data_sz 406297433704153)
            (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 12))))[1]? =
            some (some (Val.Vlong 0)) := hvs1
        exact ev_frame hL2.frame hgetc (by decide)
          (show (decls fn_ringbuf_avail_data_sz)[1].2 = T0 from by rfl)
          (by rfl) (by rfl) (by simpa [Val.loadResult, fn_ringbuf_avail_data_sz] using hv)
      csp_simple
      csp_ret
      intro m' h1 h2
      exact ⟨rfl, rfl⟩

/-- Symbol of the `min_ul` helper inside this program (identifier 91787719830). -/
theorem find_min_id : Genv.findSymbol (globalenvC p).genvGenv 91787719830 = some 57 := by
  decide +kernel

theorem find_min_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "min_ul") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_min_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_min_ul) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd_min : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "min_ul") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_min_ul := by
  intro b fd' hb hf
  rw [find_min_sym] at hb
  cases hb
  rw [find_min_fd] at hf
  cases hf
  rfl

def minAvailSpec : Spec.{0} where
  X := Int × Int
  Pre := fun _ args x =>
    UR 64 x.1 ∧ UR 64 x.2 ∧
      args = [Val.Vlong (Wrd.repr 64 x.1), Val.Vlong (Wrd.repr 64 x.2)]
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = Val.Vlong (Wrd.repr 64 (if x.1 < x.2 then x.1 else x.2)) ∧
      Mem.UnchangedOn (fun _ _ => True) m m'

theorem cmpOlt_vlong_av {m : Mem} {a b : Int} (ha : UR 64 a) (hb : UR 64 b) :
    semBinaryOperation (PTree.empty : CompositeEnv) BinaryOperation.Olt
      (Val.Vlong (Wrd.repr 64 a)) T0 (Val.Vlong (Wrd.repr 64 b)) T0 m =
      some (Val.ofBool (decide (a < b))) := by
  have hc1 : semCast (Val.Vlong (Wrd.repr 64 a)) T0 T0 m = some (Val.Vlong (Wrd.repr 64 a)) := by
    show semCast (Val.Vlong (Wrd.repr 64 a)) T0 T0 m = _
    unfold semCast
    rw [show classifyCast T0 T0 = CastCase.pointer from rfl]
    simp [Archi.ptr64]
  have hc2 : semCast (Val.Vlong (Wrd.repr 64 b)) T0 T0 m = some (Val.Vlong (Wrd.repr 64 b)) := by
    show semCast (Val.Vlong (Wrd.repr 64 b)) T0 T0 m = _
    unfold semCast
    rw [show classifyCast T0 T0 = CastCase.pointer from rfl]
    simp [Archi.ptr64]
  show (match semCast (Val.Vlong (Wrd.repr 64 a)) T0 T0 m,
      semCast (Val.Vlong (Wrd.repr 64 b)) T0 T0 m with
    | some v1', some v2' =>
      some (Val.ofBool (Wrd.cmpu Comparison.Clt
        (match v1' with | Val.Vlong n1 => n1 | _ => Wrd.repr 64 0)
        (match v2' with | Val.Vlong n2 => n2 | _ => Wrd.repr 64 0)))
    | _, _ => none) = some (Val.ofBool (decide (a < b)))
  rw [hc1, hc2]
  simp only [Wrd.cmpu, ltu_repr ha hb]

theorem minAvail_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, minAvailSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_min_ul) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS, hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (minAvailSpec.Post x args m) n E0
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
    have hget0 : e.get 74 = some (m.nextblock + 0, T0) := by
      have := hL.get (x := 74) (ty := T0) (by decide) (by rfl) (by rfl)
      simpa [hidx0] using this
    have hget1 : e.get 75 = some (m.nextblock + 1, T0) := by
      have := hL.get (x := 75) (ty := T0) (by decide) (by rfl) (by rfl)
      simpa [hidx1] using this
    have hv0 : vs[0]? = some (some (Val.Vlong (Wrd.repr 64 x.1))) := by rfl
    have hv1 : vs[1]? = some (some (Val.Vlong (Wrd.repr 64 x.2))) := by rfl
    have harg0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 74 T0) T0) (Val.Vlong (Wrd.repr 64 x.1)) :=
      ev_frame hL.frame hget0 (by decide) (by rfl) (by rfl) (by rfl) hv0
    have harg1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 75 T0) T0) (Val.Vlong (Wrd.repr 64 x.2)) :=
      ev_frame hL.frame hget1 (by decide) (by rfl) (by rfl) (by rfl) hv1
    have hcmp : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Olt (Expr.Evalof (Expr.Evar 74 T0) T0)
          (Expr.Evalof (Expr.Evar 75 T0) T0) T1)
        (Val.ofBool (decide (x.1 < x.2))) :=
      ev_binop harg0 harg1 (cmpOlt_vlong_av hx1 hx2)
    have hb : boolVal (Val.ofBool (decide (x.1 < x.2))) T1 m₂ =
        some (decide (x.1 < x.2)) := boolVal_ofBool _ _ _ _
    apply wp_condition_at (a := Expr.Econdition
        (Expr.Ebinop BinaryOperation.Olt (Expr.Evalof (Expr.Evar 74 T0) T0)
          (Expr.Evalof (Expr.Evar 75 T0) T0) T1)
        (Expr.Evalof (Expr.Evar 74 T0) T0)
        (Expr.Evalof (Expr.Evar 75 T0) T0) T0)
      (C := fun x => x)
      (r1 := Expr.Ebinop BinaryOperation.Olt (Expr.Evalof (Expr.Evar 74 T0) T0)
          (Expr.Evalof (Expr.Evar 75 T0) T0) T1)
      (r2 := Expr.Evalof (Expr.Evar 74 T0) T0)
      (r3 := Expr.Evalof (Expr.Evar 75 T0) T0) (ty := T0)
    · rfl
    · exact hcmp
    · exact hb
    · by_cases hlt : x.1 < x.2
      · have hbtrue : decide (x.1 < x.2) = true := by simp [hlt]
        rw [if_pos hbtrue]
        apply wp_paren_at (a := Expr.Eparen (Expr.Evalof (Expr.Evar 74 T0) T0) T0 T0)
        · rfl
        · exact harg0
        · rfl
        · csp_ret
          intro m' h1 h2
          dsimp [minAvailSpec]
          rw [if_pos hlt]
          exact ⟨rfl, rfl, by simpa using h1⟩
      · have hbfalse : decide (x.1 < x.2) = false := by simp [hlt]
        rw [if_neg (by simp [hbfalse])]
        apply wp_paren_at (a := Expr.Eparen (Expr.Evalof (Expr.Evar 75 T0) T0) T0 T0)
        · rfl
        · exact harg1
        · rfl
        · csp_ret
          intro m' h1 h2
          dsimp [minAvailSpec]
          rw [if_neg hlt]
          exact ⟨rfl, rfl, by simpa using h1⟩

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem minAvail_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_min_ul)
      (minAvailSpec.full (globalenvC p) (CFundef.Internal fn_min_ul)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (minAvail_body S hS (LocalStore.genvOk_of_check check_p))

theorem minAvail_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "min_ul" minAvailSpec.Pre minAvailSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd_min (minAvail_specOK S hS)

theorem minAvail_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "min_ul" minAvailSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd_min (minAvail_specOK S hS)


theorem semSub_vlong (cenv : CompositeEnv) {m : Mem} {a b : Int} :
    semBinaryOperation cenv BinaryOperation.Osub
      (Val.Vlong (Wrd.repr 64 a)) T0 (Val.Vlong (Wrd.repr 64 b)) T0 m =
      some (Val.Vlong (Wrd.repr 64 (a - b))) := by
  show (match semCast (Val.Vlong (Wrd.repr 64 a)) T0 T0 m,
      semCast (Val.Vlong (Wrd.repr 64 b)) T0 T0 m with
    | some v1', some v2' =>
      some (Val.Vlong (Wrd.sub
        (match v1' with | Val.Vlong n1 => n1 | _ => Wrd.repr 64 0)
        (match v2' with | Val.Vlong n2 => n2 | _ => Wrd.repr 64 0)))
    | _, _ => none) = _
  have hc1 : semCast (Val.Vlong (Wrd.repr 64 a)) T0 T0 m = some (Val.Vlong (Wrd.repr 64 a)) := by
    show semCast (Val.Vlong (Wrd.repr 64 a)) T0 T0 m = _
    unfold semCast
    rw [show classifyCast T0 T0 = CastCase.pointer from rfl]
    simp [Archi.ptr64]
  have hc2 : semCast (Val.Vlong (Wrd.repr 64 b)) T0 T0 m = some (Val.Vlong (Wrd.repr 64 b)) := by
    show semCast (Val.Vlong (Wrd.repr 64 b)) T0 T0 m = _
    unfold semCast
    rw [show classifyCast T0 T0 = CastCase.pointer from rfl]
    simp [Archi.ptr64]
  rw [hc1, hc2]
  simp only [Wrd.sub, Wrd.repr]
  exact congrArg (fun v => some (Val.Vlong v)) (by
    change Wrd.sub (Wrd.repr 64 a) (Wrd.repr 64 b) = Wrd.repr 64 (a - b)
    exact sub_repr a b)

/-- Spec (overwrite path): `overwrite_mode = 1`, `cons = 4`, `prod = 12`,
`over = 8` yields `min(8, 4) = 4` via the `min_ul` helper. -/
def availSpecOW : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs] ∧ b < m.nextblock ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint 1) ∧
      Mem.load .Mint64 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 16))) =
        some (Val.Vlong 4) ∧
      Mem.load .Mint64 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 24))) =
        some (Val.Vlong 12) ∧
      Mem.load .Mint64 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 32))) =
        some (Val.Vlong 8)
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vlong 4

theorem off_over : fieldOffset (globalenvC p).genvCenv 436258547854865744062424
    [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1,
      Member.Member_plain 6816539866380433978892 T0, Member.Member_plain 6816539866369692632793 T0,
      Member.Member_plain 436258547854865744062424 T0] = .OK (32, Bitfield.Full) := by rfl

theorem overwrite_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, availSpecOW.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_ringbuf_avail_data_sz) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (availSpecOW.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_ringbuf_avail_data_sz) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hov, hcons, hprod, hover⟩
  subst hargs
  apply wp_entry_loc (f := fn_ringbuf_avail_data_sz)
  · show entryCheck (globalenvC p).genvCenv fn_ringbuf_avail_data_sz = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_ringbuf_avail_data_sz = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_ringbuf_avail_data_sz
    have hu := frame_mem fn_ringbuf_avail_data_sz e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hcons₂ : Mem.load .Mint64 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 16))) =
        some (Val.Vlong 4) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hcons
    have hvs0 : (entryVals fn_ringbuf_avail_data_sz [Val.Vptr b ofs])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have harg0 := arg_ptr_eval e m m₂ _ b ofs hL hvs0
    have hd0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg0
      · rfl
      · rfl
      · rfl
    have hlv_of : ∀ (fid : Ident) (ft : CType) (boat : Int)
        (hoff : fieldOffset (globalenvC p).genvCenv fid
          [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1,
            Member.Member_plain 6816539866380433978892 T0, Member.Member_plain 6816539866369692632793 T0,
            Member.Member_plain 436258547854865744062424 T0] = .OK (boat, Bitfield.Full)),
        Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) fid ft) b
          (Ptrofs.add ofs (Ptrofs.repr boat)) .Full := by
      intro fid ft boat hoff
      apply lv_field
      · exact hd0
      · rfl
      · exact co_ok
      · exact hoff
    have hconsL := hlv_of 6816539866380433978892 T0 16 off_cons
    have hconsE := ev_load hconsL rfl rfl rfl (by simpa [Mem.loadv] using hcons₂)
    csp_steps
    csp_set
    intro m1 hL1
    have hu1 : Mem.UnchangedOn (fun b _ => b < m.nextblock) m m1 :=
      frame_mem fn_ringbuf_avail_data_sz e m m1 _ hL1
    have hov1 : Mem.load .Mint32 m1 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint 1) :=
      Mem.load_unchangedOn hu1 hbval (fun o _ _ => by omega) hov
    have harg1 := arg_ptr_eval e m m1 _ b ofs hL1 hvs0
    have hd1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg1
      · rfl
      · rfl
      · rfl
    have hlv1 : ∀ (fid : Ident) (ft : CType) (boat : Int)
        (hoff : fieldOffset (globalenvC p).genvCenv fid
          [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1,
            Member.Member_plain 6816539866380433978892 T0, Member.Member_plain 6816539866369692632793 T0,
            Member.Member_plain 436258547854865744062424 T0] = .OK (boat, Bitfield.Full)),
        Cstrategy.EvalSimpleLvalue (globalenvC p) e m1
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) fid ft) b
          (Ptrofs.add ofs (Ptrofs.repr boat)) .Full := by
      intro fid ft boat hoff
      apply lv_field
      · exact hd1
      · rfl
      · exact co_ok
      · exact hoff
    have hovE1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
          23637241619428918858409944 T1) T1) (Val.Vint 1) :=
      ev_load (hlv1 23637241619428918858409944 T1 8 off_ov) rfl rfl rfl (by simpa [Mem.loadv] using hov1)
    apply wp_det det_val_do
    apply wp_det det_skip_seq
    apply wp_det det_if
    apply wp_simple (r := Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
        23637241619428918858409944 T1) T1) (v := Val.Vint 1)
    · rfl
    · intro _ _ h; cases h
    · exact hovE1
    have hoverL1 := hlv1 436258547854865744062424 T0 32 off_over
    have hover1 : Mem.load .Mint64 m1 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 32))) =
        some (Val.Vlong 8) :=
      Mem.load_unchangedOn hu1 hbval (fun o _ _ => by omega) hover
    have hoverE1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
          436258547854865744062424 T0) T0) (Val.Vlong 8) :=
      ev_load hoverL1 rfl rfl rfl (by simpa [Mem.loadv] using hover1)
    apply wp_val_if (v := Val.Vint 1) (ty := T1) (b := true)
      (boolVal_int (x := 1) Signedness.Signed noattr m1 ⟨by decide, by decide⟩)
    · intro hb
      apply wp_det det_seq
      apply wp_det det_do
      csp_set
      intro m2 hL2
      apply wp_det det_val_do
      apply wp_det det_skip_seq
      apply wp_det det_seq
      apply wp_det det_do
      have hu2 := frame_mem fn_ringbuf_avail_data_sz e m m2 _ hL2
      have hprod2 : Mem.load .Mint64 m2 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 24))) =
          some (Val.Vlong 12) :=
        Mem.load_unchangedOn hu2 hbval (fun o _ _ => by omega) hprod
      have harg2 := arg_ptr_eval e m m2 _ b ofs hL2 hvs0
      have hd2 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) (Val.Vptr b ofs) := by
        apply ev_copy
        · apply lv_deref; exact harg2
        · rfl
        · rfl
        · rfl
      have hprodL2 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m2
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14)
            6816539866369692632793 T0) b (Ptrofs.add ofs (Ptrofs.repr 24)) .Full := by
        apply lv_field
        · exact hd2
        · rfl
        · exact co_ok
        · exact off_prod
      have hprodE2 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
            6816539866369692632793 T0) T0) (Val.Vlong 12) :=
        ev_load hprodL2 rfl rfl rfl (by simpa [Mem.loadv] using hprod2)
      csp_set
      intro m3 hL3
      apply wp_det det_val_do
      apply wp_det det_skip_seq
      apply wp_det det_return_some
      -- frame locals: 1 = cons (4), 2 = prod (12), 3 = over (8)
      have hget1 : e.get 406297437632012 = some (m.nextblock + 1, T0) := by
        have h := hL3.get (x := 406297437632012) (ty := T0)
          (by decide) (by rfl) (by rfl)
        change e.get 406297437632012 = some (m.nextblock + 1, T0) at h
        exact h
      have hget2 : e.get 406297433704153 = some (m.nextblock + 2, T0) := by
        have h := hL3.get (x := 406297433704153) (ty := T0)
          (by decide) (by rfl) (by rfl)
        change e.get 406297433704153 = some (m.nextblock + 2, T0) at h
        exact h
      have hget3 : e.get 406297437333464 = some (m.nextblock + 3, T0) := by
        have h := hL3.get (x := 406297437333464) (ty := T0)
          (by decide) (by rfl) (by rfl)
        change e.get 406297437333464 = some (m.nextblock + 3, T0) at h
        exact h
      have hv_list : (((entryVals fn_ringbuf_avail_data_sz [Val.Vptr b ofs]).set 1
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 4)))).set 2
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 12)))).set 3
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 8))) =
          [some (Val.Vptr b ofs), some (Val.Vlong 4), some (Val.Vlong 12), some (Val.Vlong 8)] := by
        simp only [entryVals, fn_ringbuf_avail_data_sz]
        rfl
      have hidx1 : idx fn_ringbuf_avail_data_sz 406297437632012 = 1 := by decide
      have hidx2 : idx fn_ringbuf_avail_data_sz 406297433704153 = 2 := by decide
      have hidx3 : idx fn_ringbuf_avail_data_sz 406297437333464 = 3 := by decide
      have hvs1 : ((((entryVals fn_ringbuf_avail_data_sz [Val.Vptr b ofs]).set (idx fn_ringbuf_avail_data_sz 406297437632012)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 4)))).set (idx fn_ringbuf_avail_data_sz 406297433704153)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 12)))).set (idx fn_ringbuf_avail_data_sz 406297437333464)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 8))))[1]? =
          some (some (Val.Vlong 4)) := by
        rw [hidx1, hidx2, hidx3]; rw [hv_list]; rfl
      have hvs2 : ((((entryVals fn_ringbuf_avail_data_sz [Val.Vptr b ofs]).set (idx fn_ringbuf_avail_data_sz 406297437632012)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 4)))).set (idx fn_ringbuf_avail_data_sz 406297433704153)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 12)))).set (idx fn_ringbuf_avail_data_sz 406297437333464)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 8))))[2]? =
          some (some (Val.Vlong 12)) := by
        rw [hidx1, hidx2, hidx3]; rw [hv_list]; rfl
      have hvs3 : ((((entryVals fn_ringbuf_avail_data_sz [Val.Vptr b ofs]).set (idx fn_ringbuf_avail_data_sz 406297437632012)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 4)))).set (idx fn_ringbuf_avail_data_sz 406297433704153)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 12)))).set (idx fn_ringbuf_avail_data_sz 406297437333464)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong 8))))[3]? =
          some (some (Val.Vlong 8)) := by
        rw [hidx1, hidx2, hidx3]; rw [hv_list]; rfl
      have harg_cons : Cstrategy.EvalSimpleRvalue (globalenvC p) e m3
          (.Evalof (.Evar 406297437632012 T0) T0) (Val.Vlong 4) :=
        ev_frame hL3.frame hget1 (by decide) (show (decls fn_ringbuf_avail_data_sz)[1].2 = T0 from by rfl)
          (by rfl) (by rfl) hvs1
      have harg_prod : Cstrategy.EvalSimpleRvalue (globalenvC p) e m3
          (.Evalof (.Evar 406297433704153 T0) T0) (Val.Vlong 12) :=
        ev_frame hL3.frame hget2 (by decide) (show (decls fn_ringbuf_avail_data_sz)[2].2 = T0 from by rfl)
          (by rfl) (by rfl) hvs2
      have harg_over : Cstrategy.EvalSimpleRvalue (globalenvC p) e m3
          (.Evalof (.Evar 406297437333464 T0) T0) (Val.Vlong 8) :=
        ev_frame hL3.frame hget3 (by decide) (show (decls fn_ringbuf_avail_data_sz)[3].2 = T0 from by rfl)
          (by rfl) (by rfl) hvs3
      -- arguments: `prod - cons = 12 - 4 = 8` and `prod - over = 12 - 8 = 4`
      have hsub1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m3
          (Expr.Ebinop BinaryOperation.Osub (.Evalof (.Evar 406297433704153 T0) T0)
            (.Evalof (.Evar 406297437632012 T0) T0) T0) (Val.Vlong 8) :=
        ev_binop harg_prod harg_cons (by
          have h := semSub_vlong (globalenvC p).genvCenv (m := m3)
            (a := 12) (b := 4)
          rw [show Wrd.repr 64 12 = (12 : Wrd 64) from rfl,
              show Wrd.repr 64 4 = (4 : Wrd 64) from rfl,
              show Wrd.repr 64 (12 - 4) = (8 : Wrd 64) from rfl] at h
          exact h)
      have hsub2 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m3
          (Expr.Ebinop BinaryOperation.Osub (.Evalof (.Evar 406297433704153 T0) T0)
            (.Evalof (.Evar 406297437333464 T0) T0) T0) (Val.Vlong 4) :=
        ev_binop harg_prod harg_over (by
          have h := semSub_vlong (globalenvC p).genvCenv (m := m3)
            (a := 12) (b := 8)
          rw [show Wrd.repr 64 12 = (12 : Wrd 64) from rfl,
              show Wrd.repr 64 8 = (8 : Wrd 64) from rfl,
              show Wrd.repr 64 (12 - 8) = (4 : Wrd 64) from rfl] at h
          exact h)
      have hargsL : Cstrategy.EvalSimpleList (globalenvC p) e m3
          (Exprlist.Econs
            (Expr.Ebinop BinaryOperation.Osub (.Evalof (.Evar 406297433704153 T0) T0)
              (.Evalof (.Evar 406297437632012 T0) T0) T0)
            (Exprlist.Econs
              (Expr.Ebinop BinaryOperation.Osub (.Evalof (.Evar 406297433704153 T0) T0)
                (.Evalof (.Evar 406297437333464 T0) T0) T0) Exprlist.Enil))
          [T0, T0] [Val.Vlong 8, Val.Vlong 4] := by
        apply evl_cons
        · exact hsub1
        · rfl
        · apply evl_cons
          · exact hsub2
          · rfl
          · exact evl_nil
      have hsym : (globalenvC p).genvGenv.findSymbol 91787719830 = some 57 := by
        decide +kernel
      have hnone : e.get 91787719830 = none := by
        apply Loc.get_none hL3
        decide
      have hrf : Cstrategy.EvalSimpleRvalue (globalenvC p) e m3
          (Expr.Evalof (Expr.Evar 91787719830 T16) T16) (Val.Vptr 57 Ptrofs.zero) := by
        apply ev_ref
        · exact lv_global hnone hsym
        · rfl
        · rfl
        · rfl
      have hfdf : Genv.findFunct (globalenvC p).genvGenv (Val.Vptr 57 Ptrofs.zero) =
          some (CFundef.Internal fn_min_ul) := by
        unfold Genv.findFunct
        simp only [Ptrofs.zero]
        show (if (0 == 0) = true then (globalenvC p).genvGenv.findFunctPtr 57 else none) = _
        simp only [beq_self_eq_true, ite_true]
        exact find_min_fd
      refine wp_call_ok (a := Expr.Ecall
          (Expr.Evalof (Expr.Evar 91787719830 T16) T16)
          (Exprlist.Econs
            (Expr.Ebinop BinaryOperation.Osub (.Evalof (.Evar 406297433704153 T0) T0)
              (.Evalof (.Evar 406297437632012 T0) T0) T0)
            (Exprlist.Econs
              (Expr.Ebinop BinaryOperation.Osub (.Evalof (.Evar 406297433704153 T0) T0)
                (.Evalof (.Evar 406297437333464 T0) T0) T0) Exprlist.Enil)) T0)
        (C := fun x => x)
        (rf := Expr.Evalof (Expr.Evar 91787719830 T16) T16)
        (rargs := Exprlist.Econs
            (Expr.Ebinop BinaryOperation.Osub (.Evalof (.Evar 406297433704153 T0) T0)
              (.Evalof (.Evar 406297437632012 T0) T0) T0)
            (Exprlist.Econs
              (Expr.Ebinop BinaryOperation.Osub (.Evalof (.Evar 406297433704153 T0) T0)
                (.Evalof (.Evar 406297437333464 T0) T0) T0) Exprlist.Enil))
        (ty := T0) (targs := [T0, T0]) (tres := T0) (cconv := ccDefault)
        (vf := Val.Vptr 57 Ptrofs.zero) (vargs := [Val.Vlong 8, Val.Vlong 4])
        (fd := CFundef.Internal fn_min_ul) (sp := minAvailSpec)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · exact hrf
      · exact hargsL
      · exact hfdf
      · rfl
      · exact minAvail_specOK S hS
      · refine ⟨(8, 4), ⟨by decide, by decide, rfl⟩, ?_⟩
        intro t₁ v m' hpost hu2
        rcases hpost with ⟨rfl, hv, huall⟩
        subst hv
        -- callee left all memory unchanged: rebuild the caller's local state at m'
        have hloc : Loc (globalenvC p) fn_ringbuf_avail_data_sz e m (fun _ _ => False) m' _ :=
          loc_unchanged hL3 huall (fun _ _ => trivial)
        refine wp_ret_loc (c := _) (Q := availSpecOW.Post x [Val.Vptr b ofs] m) (n := n)
          (t := E0) (k := .Kstop) (v := _) (ty := T0) (v2 := Val.Vlong 4) hloc ?_ ?_ ?_
        · rfl
        · rfl
        · intro m'' h1 h2
          exact ⟨rfl, rfl⟩
    · intro hb; exfalso; exact absurd hb (by decide)

theorem avail_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_ringbuf_avail_data_sz)
      (availSpec.full (globalenvC p) (CFundef.Internal fn_ringbuf_avail_data_sz)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (avail_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem avail_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "ringbuf_avail_data_sz" availSpec.Pre availSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (avail_specOK S hS)

theorem avail_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "ringbuf_avail_data_sz" availSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (avail_specOK S hS)

theorem overwrite_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_ringbuf_avail_data_sz)
      (availSpecOW.full (globalenvC p) (CFundef.Internal fn_ringbuf_avail_data_sz)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (overwrite_body S hS (LocalStore.genvOk_of_check check_p))

theorem overwrite_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "ringbuf_avail_data_sz" availSpecOW.Pre availSpecOW.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (overwrite_specOK S hS)

theorem overwrite_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "ringbuf_avail_data_sz" availSpecOW.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (overwrite_specOK S hS)

end Klean.RingbufAvail

