import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Testing.RingbufWakeupSrc
import Klean.Testing.RingbufWakeupProg

/-!
WP proof for the unmodified kernel helper extract `c/kernel/ringbuf_wakeup.c`:
the wakeup decision of `bpf_ringbuf_commit` in `kernel/bpf/ringbuf.c`
(`flags & BPF_RB_FORCE_WAKEUP`; otherwise `(consumer_pos & mask) == rec_pos`
and `!(flags & BPF_RB_NO_WAKEUP)`).

Spec: `consumer_pos = 4`, `mask = 15`, `rec_pos = 4`, `flags = 0`;
the call queues the work item (returns 1).
-/
namespace Klean.RingbufWakeup

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.RingbufWakeupSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.RingbufWakeup.p

theorem wf : VerifierWF.Wf Klean.Testing.RingbufWakeupSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

def co1 : Composite :=
  { coSu := StructOrUnion.Struct,
    coMembers := [Member.Member_plain 22135446 T0,
      Member.Member_plain 6816539866380433978892 T0],
    coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 }

theorem p_ce : p.progCompEnv = PTree.set 91624399013057984075 co1 PTree.empty := by
  unfold p Klean.Testing.RingbufWakeup.p Klean.Testing.RingbufWakeupSrc.types
  rfl

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.RingbufWakeup.p Klean.Testing.RingbufWakeupSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.RingbufWakeup.p Klean.Testing.RingbufWakeupSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ringbuf_commit_wake") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_ringbuf_commit_wake) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ringbuf_commit_wake") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_ringbuf_commit_wake := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

theorem co_ok : (globalenvC p).genvCenv.get 91624399013057984075 = some co1 := by
  show p.progCompEnv.get _ = _
  rw [p_ce]
  simp only [PTree.get_set_same (by decide : 1 ≤ (91624399013057984075 : Positive))]

theorem field_cons_off : fieldOffset (globalenvC p).genvCenv 6816539866380433978892
    [Member.Member_plain 22135446 T0, Member.Member_plain 6816539866380433978892 T0] =
    .OK (8, Bitfield.Full) := by rfl

theorem field_mask_off : fieldOffset (globalenvC p).genvCenv 22135446
    [Member.Member_plain 22135446 T0, Member.Member_plain 6816539866380433978892 T0] =
    .OK (0, Bitfield.Full) := by rfl

theorem ptrofs_add_zero (ofs : Ptrofs) : Ptrofs.add ofs (Ptrofs.repr 0) = ofs := by
  rw [show Ptrofs.repr 0 = 0#64 from rfl]
  simp [Ptrofs.add, Wrd.add]

theorem frame_mem {f : Function} (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (hL : Loc (globalenvC p) f e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k pr hP hv => h.perm b o k pr ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩

theorem cast_u64 (m : Mem) (v : Wrd 64) :
    semCast (Val.Vlong v) T0 T0 m = some (Val.Vlong v) := by
  unfold semCast classifyCast
  simp only [T0, typeconv, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  rfl

theorem and_two (m : Mem) (x : Wrd 64) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oand
      (Val.Vlong x) T0 (Val.Vlong (Wrd.repr 64 2)) T0 m =
      some (Val.Vlong (Wrd.and x (Wrd.repr 64 2))) := by
  unfold semBinaryOperation semAnd semBinarith
  simp only [classifyBinarith, binarithType, semCast, classifyCast, T0, T7,
    CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  simp only [ite_true]

theorem and_rb (b : Block) (ofs : Ptrofs) (m : Mem) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oand
      (Val.Vlong (Wrd.repr 64 4)) T0 (Val.Vlong (Wrd.repr 64 15)) T0 m =
      some (Val.Vlong (Wrd.repr 64 4)) := by
  unfold semBinaryOperation semAnd semBinarith
  simp only [classifyBinarith, binarithType, semCast, classifyCast, T0, T7,
    CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  simp only [ite_true]
  have hv : (Wrd.repr 64 4).and (Wrd.repr 64 15) = Wrd.repr 64 4 := by decide
  simp only [hv]

theorem eq_rec (b : Block) (m : Mem) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oeq
      (Val.Vlong (Wrd.repr 64 4)) T0 (Val.Vlong (Wrd.repr 64 4)) T0 m =
      some (Val.ofBool true) := by
  have hc : classifyCmp T0 T0 = CmpCase.default := rfl
  unfold semBinaryOperation semCmp
  rw [hc]
  unfold semBinarith
  simp only [classifyBinarith, binarithType, semCast, classifyCast, T0, T7,
    CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  simp only [ite_true]
  have hv : Wrd.cmpu Comparison.Ceq (Wrd.repr 64 4) (Wrd.repr 64 4) = true := by decide
  simp only [hv]

/-- Spec: `mask = 15`, `consumer_pos = 4`, `rec_pos = 4`, `flags = 0`;
the consumer caught up and `NO_WAKEUP` is clear, so the work item is queued
(returns 1). -/
def wakeSpec : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs, Val.Vlong (Wrd.repr 64 4), Val.Vlong (Wrd.repr 64 0)] ∧
      b < m.nextblock ∧
      Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some (Val.Vlong (Wrd.repr 64 15)) ∧
      Mem.load .Mint64 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vlong (Wrd.repr 64 4))
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vint (Wrd.repr 32 1)

theorem wake_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, wakeSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_ringbuf_commit_wake) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (wakeSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_ringbuf_commit_wake) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hmask, hcons⟩
  subst hargs
  apply wp_entry_loc (f := fn_ringbuf_commit_wake)
  · show entryCheck (globalenvC p).genvCenv fn_ringbuf_commit_wake = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_ringbuf_commit_wake = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_ringbuf_commit_wake
    have hu := frame_mem e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hmask₂ : Mem.load .Mint64 m₂ b (Ptrofs.unsigned ofs) =
        some (Val.Vlong (Wrd.repr 64 15)) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hmask
    have hcons₂ : Mem.load .Mint64 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vlong (Wrd.repr 64 4)) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hcons
    have hget_rb : e.get 4827 = some (m.nextblock + 0, T15) := by
      have h := hL.get (x := 4827) (ty := T15) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_ringbuf_commit_wake 4827 = 0 := by rfl
      simpa [hidx] using h
    have hvs0 : (entryVals fn_ringbuf_commit_wake
        [Val.Vptr b ofs, Val.Vlong (Wrd.repr 64 4), Val.Vlong (Wrd.repr 64 0)])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have harg0 := ev_frame hL.frame hget_rb (by decide) (by rfl) (by rfl) (by rfl) hvs0
    have hd0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg0
      · rfl
      · rfl
      · rfl
    have hlv : ∀ (fid : Ident) (ft : CType) (boat : Int)
        (hoff : fieldOffset (globalenvC p).genvCenv fid
          [Member.Member_plain 22135446 T0,
            Member.Member_plain 6816539866380433978892 T0] = .OK (boat, Bitfield.Full)),
        Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) fid ft) b
          (Ptrofs.add ofs (Ptrofs.repr boat)) .Full := by
      intro fid ft boat hoff
      apply lv_field
      · exact hd0
      · rfl
      · exact co_ok
      · exact hoff
    have hconsE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
          6816539866380433978892 T0) T0) (Val.Vlong (Wrd.repr 64 4)) :=
      ev_load (hlv _ _ _ field_cons_off) rfl rfl rfl (by simpa [Mem.loadv] using hcons₂)
    have hmaskE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
          22135446 T0) T0) (Val.Vlong (Wrd.repr 64 15)) := by
      have hl := hlv 22135446 T0 0 field_mask_off
      rw [ptrofs_add_zero] at hl
      exact ev_load hl rfl rfl rfl (by simpa [Mem.loadv] using hmask₂)
    have hand : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oand
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
            6816539866380433978892 T0) T0)
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
            22135446 T0) T0) T0)
        (Val.Vlong (Wrd.repr 64 4)) :=
      ev_binop (op := BinaryOperation.Oand) (ty := T0) hconsE hmaskE (and_rb b ofs m₂)
    csp_steps
    csp_set
    intro m1 hL1
    have hget1 : e.get 6348397396891 = some (m.nextblock + 1, T0) := by
      have h := hL1.get (x := 6348397396891) (ty := T0) (by decide) (by rfl) (by rfl)
      change e.get 6348397396891 = some (m.nextblock + 1, T0) at h
      exact h
    have hget2 : e.get 1547740495 = some (m.nextblock + 2, T0) := by
      have h := hL1.get (x := 1547740495) (ty := T0) (by decide) (by rfl) (by rfl)
      change e.get 1547740495 = some (m.nextblock + 2, T0) at h
      exact h
    have hv_rec : (entryVals fn_ringbuf_commit_wake
        [Val.Vptr b ofs, Val.Vlong (Wrd.repr 64 4), Val.Vlong (Wrd.repr 64 0)])[1]? =
        some (some (Val.Vlong (Wrd.repr 64 4))) := by rfl
    have hv_fl : (entryVals fn_ringbuf_commit_wake
        [Val.Vptr b ofs, Val.Vlong (Wrd.repr 64 4), Val.Vlong (Wrd.repr 64 0)])[2]? =
        some (some (Val.Vlong (Wrd.repr 64 0))) := by rfl
    have hrecE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (.Evalof (.Evar 6348397396891 T0) T0) (Val.Vlong (Wrd.repr 64 4)) := by
      have hj : 1 < (decls fn_ringbuf_commit_wake).length := by decide
      have hty : (decls fn_ringbuf_commit_wake)[1].2 = T0 := by rfl
      have hc : declChunk (globalenvC p).genvCenv T0 = some .Mint64 := by decide
      have hvol : typeIsVolatile T0 = false := by decide
      exact ev_frame hL1.frame hget1 hj hty hc hvol hv_rec
    have hflE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (.Evalof (.Evar 1547740495 T0) T0) (Val.Vlong (Wrd.repr 64 0)) := by
      have hj : 2 < (decls fn_ringbuf_commit_wake).length := by decide
      have hty : (decls fn_ringbuf_commit_wake)[2].2 = T0 := by rfl
      have hc : declChunk (globalenvC p).genvCenv T0 = some .Mint64 := by decide
      have hvol : typeIsVolatile T0 = false := by decide
      exact ev_frame hL1.frame hget2 hj hty hc hvol hv_fl
    apply wp_det det_val_do
    apply wp_det det_skip_seq
    apply wp_det det_seq
    apply wp_det det_if
    have hand2 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (Expr.Ebinop BinaryOperation.Oand (.Evalof (.Evar 1547740495 T0) T0)
          (.Eval (Val.Vlong (Wrd.repr 64 2)) T0) T0) (Val.Vlong (Wrd.repr 64 0)) :=
      ev_binop hflE (ev_val _ _) (by
        have h := and_two m1 (Wrd.repr 64 0)
        have hv : Wrd.and (Wrd.repr 64 0) (Wrd.repr 64 2) = Wrd.repr 64 0 := by decide
        have ht1 : ((Expr.Evar 1547740495 T0).Evalof T0).typeof = T0 := rfl
        have ht2 : (Expr.Eval (Val.Vlong (Wrd.repr 64 2)) T0).typeof = T0 := rfl
        rw [ht1, ht2, h, hv])
    apply wp_simple (r := Expr.Ebinop BinaryOperation.Oand (.Evalof (.Evar 1547740495 T0) T0)
      (.Eval (Val.Vlong (Wrd.repr 64 2)) T0) T0) (v := Val.Vlong (Wrd.repr 64 0))
    · rfl
    · intro _ _ h; cases h
    · exact hand2
    apply wp_val_if (v := Val.Vlong (Wrd.repr 64 0)) (ty := T0) (b := false)
      (by
        unfold boolVal classifyBool
        simp only [typeconv, T0, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
        rfl)
    · intro hb; cases hb
    · intro hb
      apply wp_det det_skip_seq
      apply wp_det det_seq
      apply wp_det det_if
      -- local `cons_pos` = 4
      have hgetc : e.get 406297437632012 = some (m.nextblock + 3, T0) := by
        have h := hL1.get (x := 406297437632012) (ty := T0) (by decide) (by rfl) (by rfl)
        change e.get 406297437632012 = some (m.nextblock + 3, T0) at h
        exact h
      have hvc : (((entryVals fn_ringbuf_commit_wake
          [Val.Vptr b ofs, Val.Vlong (Wrd.repr 64 4), Val.Vlong (Wrd.repr 64 0)]).set
          (idx fn_ringbuf_commit_wake 406297437632012)
          (some (Val.loadResult MemoryChunk.Mint64 (Val.Vlong (Wrd.repr 64 4))))))[idx fn_ringbuf_commit_wake 406297437632012]? =
          some (some (Val.Vlong (Wrd.repr 64 4))) := by
        rw [show idx fn_ringbuf_commit_wake 406297437632012 = 3 from rfl]
        rw [List.getElem?_set_self]
        · rfl
        · have hl : (entryVals fn_ringbuf_commit_wake
              [Val.Vptr b ofs, Val.Vlong (Wrd.repr 64 4), Val.Vlong (Wrd.repr 64 0)]).length = 4 := by
            simp only [entryVals, fn_ringbuf_commit_wake]
            rfl
          rw [hl]; decide
      have hcons_val : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
          (.Evalof (.Evar 406297437632012 T0) T0) (Val.Vlong (Wrd.repr 64 4)) := by
        have hj : 3 < (decls fn_ringbuf_commit_wake).length := by decide
        have hty : (decls fn_ringbuf_commit_wake)[3].2 = T0 := by rfl
        have hc : declChunk (globalenvC p).genvCenv T0 = some .Mint64 := by decide
        have hvol : typeIsVolatile T0 = false := by decide
        exact ev_frame hL1.frame hgetc hj hty hc hvol hvc
      have heq : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
          (Expr.Ebinop BinaryOperation.Oeq (.Evalof (.Evar 406297437632012 T0) T0)
            (.Evalof (.Evar 6348397396891 T0) T0) T7)
          (Val.ofBool true) :=
        ev_binop hcons_val hrecE (eq_rec b m1)
      have hseq : Exec.findRedex .RV
          ((Expr.Ebinop BinaryOperation.Oeq (.Evalof (.Evar 406297437632012 T0) T0)
              (.Evalof (.Evar 6348397396891 T0) T0) T7).Eseqand
            (Expr.Eunop UnaryOperation.Onotbool
              (Expr.Ebinop BinaryOperation.Oand (.Evalof (.Evar 1547740495 T0) T0)
                (.Eval (Val.Vlong (Wrd.repr 64 1)) T0) T0) T7) T7) =
          some ((fun x => x), ((Expr.Ebinop BinaryOperation.Oeq (.Evalof (.Evar 406297437632012 T0) T0)
              (.Evalof (.Evar 6348397396891 T0) T0) T7).Eseqand
            (Expr.Eunop UnaryOperation.Onotbool
              (Expr.Ebinop BinaryOperation.Oand (.Evalof (.Evar 1547740495 T0) T0)
                (.Eval (Val.Vlong (Wrd.repr 64 1)) T0) T0) T7) T7)) := rfl
      apply wp_seqand_at
        (C := fun x => x)
        (r1 := Expr.Ebinop BinaryOperation.Oeq (.Evalof (.Evar 406297437632012 T0) T0)
            (.Evalof (.Evar 6348397396891 T0) T0) T7)
        (r2 := Expr.Eunop UnaryOperation.Onotbool
            (Expr.Ebinop BinaryOperation.Oand (.Evalof (.Evar 1547740495 T0) T0)
              (.Eval (Val.Vlong (Wrd.repr 64 1)) T0) T0) T7)
        (ty := T7) (v := Val.ofBool true)
        (b := true)
      · exact hseq
      · exact heq
      · exact boolVal_ofBool true Signedness.Signed noattr m1
      · simp only [if_true]
        have hand1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
            (Expr.Ebinop BinaryOperation.Oand (.Evalof (.Evar 1547740495 T0) T0)
              (.Eval (Val.Vlong (Wrd.repr 64 1)) T0) T0) (Val.Vlong (Wrd.repr 64 0)) :=
          ev_binop hflE (ev_val _ _) (by
            have h := and_two m1 (Wrd.repr 64 0)
            have hv : Wrd.and (Wrd.repr 64 0) (Wrd.repr 64 1) = Wrd.repr 64 0 := by decide
            have ht1 : ((Expr.Evar 1547740495 T0).Evalof T0).typeof = T0 := rfl
            have ht2 : (Expr.Eval (Val.Vlong (Wrd.repr 64 1)) T0).typeof = T0 := rfl
            rw [ht1, ht2]
            unfold semBinaryOperation semAnd semBinarith
            simp only [classifyBinarith, binarithType, semCast, classifyCast, T0, T7,
              CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
            simp only [ite_true]
            rw [hv])
        have hnb : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
            (Expr.Eunop UnaryOperation.Onotbool
              (Expr.Ebinop BinaryOperation.Oand (.Evalof (.Evar 1547740495 T0) T0)
                (.Eval (Val.Vlong (Wrd.repr 64 1)) T0) T0) T7) (Val.ofBool true) :=
          ev_unop (op := UnaryOperation.Onotbool) (ty := T7) hand1 (by
            unfold semUnaryOperation semNotbool
            have hv : boolVal (Val.Vlong (Wrd.repr 64 0)) T0 m1 = some false := by
              unfold boolVal classifyBool
              simp only [typeconv, T0, CType.removeAttributes, CType.changeAttributes,
                noattr, Archi.ptr64]
              rfl
            have ht : ((Expr.Ebinop BinaryOperation.Oand (.Evalof (.Evar 1547740495 T0) T0)
                (.Eval (Val.Vlong (Wrd.repr 64 1)) T0) T0).typeof) = T0 := rfl
            rw [ht, hv]
            rfl)
        apply wp_paren_at (C := fun x => x)
          (r := Expr.Eunop UnaryOperation.Onotbool
              (Expr.Ebinop BinaryOperation.Oand (.Evalof (.Evar 1547740495 T0) T0)
                (.Eval (Val.Vlong (Wrd.repr 64 1)) T0) T0) T7)
          (tycast := typeBool) (ty := T7)
          (v1 := Val.ofBool true) (v := Val.ofBool true)
        · show Exec.findRedex .RV
            (Expr.Eparen (Expr.Eunop UnaryOperation.Onotbool
              (Expr.Ebinop BinaryOperation.Oand (.Evalof (.Evar 1547740495 T0) T0)
                (.Eval (Val.Vlong (Wrd.repr 64 1)) T0) T0) T7) typeBool T7) =
            some ((fun x => x), Expr.Eparen (Expr.Eunop UnaryOperation.Onotbool
              (Expr.Ebinop BinaryOperation.Oand (.Evalof (.Evar 1547740495 T0) T0)
                (.Eval (Val.Vlong (Wrd.repr 64 1)) T0) T0) T7) typeBool T7)
          rfl
        · exact hnb
        · rfl
        apply wp_val_if (v := Val.ofBool true) (ty := T7) (b := true)
          (boolVal_ofBool true Signedness.Signed noattr m1)
        · intro hb
          csp_steps
          csp_ret
          intro m' h1 h2
          exact ⟨rfl, rfl⟩
        · intro hb; cases hb

theorem wake_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_ringbuf_commit_wake)
      (wakeSpec.full (globalenvC p) (CFundef.Internal fn_ringbuf_commit_wake)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (wake_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem wake_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "ringbuf_commit_wake" wakeSpec.Pre wakeSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (wake_specOK S hS)

theorem wake_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "ringbuf_commit_wake" wakeSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (wake_specOK S hS)

end Klean.RingbufWakeup
