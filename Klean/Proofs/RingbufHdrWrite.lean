import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Testing.RingbufHdrWriteSrc
import Klean.Testing.RingbufHdrWriteProg

/-!
WP proof for the unmodified kernel helper extract `c/kernel/ringbuf_hdr_write.c`
(header publication in `__bpf_ringbuf_reserve` of `kernel/bpf/ringbuf.c`):
stores `hdr->len = size | BPF_RINGBUF_BUSY_BIT` at offset 0 and
`hdr->pg_off = pg_off` at offset 4 of the record header on the 4-byte queue.

Spec: `hdr->len = 0`, `size = 16`, `pg_off = 3`; the call stores `0x80000010`
at `hdr->len`, `3` at `hdr->pg_off`, and returns `0x80000010`.
-/
namespace Klean.RingbufHdrWrite

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.RingbufHdrWriteSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.RingbufHdrWrite.p

theorem wf : VerifierWF.Wf Klean.Testing.RingbufHdrWriteSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

def co1 : Composite :=
  { coSu := StructOrUnion.Struct,
    coMembers := [Member.Member_plain 357269 T0, Member.Member_plain 85083808793 T0],
    coAttr := noattr, coSizeof := 8, coAlignof := 4, coRank := 0 }

theorem p_ce : p.progCompEnv = PTree.set 1764209875132809405347198539 co1 PTree.empty := by
  unfold p Klean.Testing.RingbufHdrWrite.p Klean.Testing.RingbufHdrWriteSrc.types
  rfl

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.RingbufHdrWrite.p Klean.Testing.RingbufHdrWriteSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.RingbufHdrWrite.p Klean.Testing.RingbufHdrWriteSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ringbuf_write_hdr") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_ringbuf_write_hdr) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ringbuf_write_hdr") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_ringbuf_write_hdr := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

theorem co_ok : (globalenvC p).genvCenv.get 1764209875132809405347198539 = some co1 := by
  show p.progCompEnv.get _ = _
  rw [p_ce]
  simp only [PTree.get_set_same (by decide : 1 ≤ (1764209875132809405347198539 : Positive))]

theorem field_len_off : fieldOffset (globalenvC p).genvCenv 357269
    [Member.Member_plain 357269 T0, Member.Member_plain 85083808793 T0] =
    .OK (0, Bitfield.Full) := by rfl

theorem field_goff_off : fieldOffset (globalenvC p).genvCenv 85083808793
    [Member.Member_plain 357269 T0, Member.Member_plain 85083808793 T0] =
    .OK (4, Bitfield.Full) := by rfl

theorem frame_mem {f : Function} (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (hL : Loc (globalenvC p) f e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k pr hP hv => h.perm b o k pr ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩

theorem ptrofs_add_zero (ofs : Ptrofs) : Ptrofs.add ofs (Ptrofs.repr 0) = ofs := by
  rw [show Ptrofs.repr 0 = 0#64 from rfl]
  simp [Ptrofs.add, Wrd.add]

theorem cast_u32 (m : Mem) (v : Wrd 32) :
    semCast (Val.Vint v) T0 T0 m = some (Val.Vint v) := by
  unfold semCast classifyCast
  simp only [T0, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  have h2 : ((CType.Tint Intsize.I32 Signedness.Unsigned noattr == CType.Tvoid) = true) = false := by decide
  simp [h1, h2, castIntInt]

theorem or_busy (m : Mem) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oor
      (Val.Vint (Wrd.repr 32 16)) T0
      (Val.Vint (Wrd.repr 32 2147483648)) T0 m =
      some (Val.Vint (Wrd.repr 32 2147483664)) := by
  unfold semBinaryOperation semOr semBinarith
  simp only [classifyBinarith, binarithType, semCast, classifyCast, T0, T7,
    CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  have h2 : ((CType.Tint Intsize.I32 Signedness.Unsigned noattr == CType.Tvoid) = true) = false := by decide
  simp [h1, h2, castIntInt]
  have hv : Wrd.or (Wrd.repr 32 16) (Wrd.repr 32 2147483648) = Wrd.repr 32 2147483664 := by decide
  simp only [hv]

theorem shl31 (m : Mem) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oshl
      (Val.Vint (Wrd.repr 32 1)) T0 (Val.Vint (Wrd.repr 32 31)) T7 m =
      some (Val.Vint (Wrd.repr 32 2147483648)) := by
  unfold semBinaryOperation semShl semShift
  simp only [classifyShift, typeconv, T0, T7, T8, CType.removeAttributes,
    CType.changeAttributes, noattr]
  have hlt : (Wrd.repr 32 31).ltu (Wrd.iwordsize 32) = true := by decide
  simp only [hlt, ite_true]
  have hv : (Wrd.repr 32 1).shl (Wrd.repr 32 31) = Wrd.repr 32 2147483648 := by decide
  simp only [hv]

/-- Spec: `hdr->len = 0`, `size = 16`, `pg_off = 3`; the call stores
`0x80000010` at `hdr->len`, `3` at `hdr->pg_off`, and returns `0x80000010`. -/
def hdrWriteSpec : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 16), Val.Vint (Wrd.repr 32 3)] ∧
      b < m.nextblock ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned ofs) = some (Val.Vint (Wrd.repr 32 0)) ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4))) =
        some (Val.Vint (Wrd.repr 32 0)) ∧
      Mem.validAccess m .Mint32 b (Ptrofs.unsigned ofs) .Writable = true ∧
      Mem.validAccess m .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4)))
        .Writable = true ∧
      Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4)) = Ptrofs.unsigned ofs + 4
  Post := fun _ _ _ t v m' => t = E0 ∧ v = Val.Vint (Wrd.repr 32 2147483664) ∧
    ∃ b ofs, Mem.load .Mint32 m' b (Ptrofs.unsigned ofs) =
        some (Val.Vint (Wrd.repr 32 2147483664)) ∧
      Mem.load .Mint32 m' b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4))) =
        some (Val.Vint (Wrd.repr 32 3))

theorem hdrWrite_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, hdrWriteSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_ringbuf_write_hdr) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (hdrWriteSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_ringbuf_write_hdr) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hlen0, hgoff0, hvalen, hvago, hofs4⟩
  subst hargs
  apply wp_entry_loc (f := fn_ringbuf_write_hdr)
  · show entryCheck (globalenvC p).genvCenv fn_ringbuf_write_hdr = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_ringbuf_write_hdr = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_ringbuf_write_hdr
    have hu := frame_mem e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hu_caller : Mem.UnchangedOn (fun b' _ => b' < m.nextblock) m m₂ := hu
    -- parameter values and the header pointer
    have hget_hdr : e.get 373585 = some (m.nextblock + 0, T15) := by
      have h := hL.get (x := 373585) (ty := T15) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_ringbuf_write_hdr 373585 = 0 := by rfl
      simpa [hidx] using h
    have hget_size : e.get 20591772 = some (m.nextblock + 1, T0) := by
      have h := hL.get (x := 20591772) (ty := T0) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_ringbuf_write_hdr 20591772 = 1 := by rfl
      simpa [hidx] using h
    have hget_goff : e.get 85083808793 = some (m.nextblock + 2, T0) := by
      have h := hL.get (x := 85083808793) (ty := T0) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_ringbuf_write_hdr 85083808793 = 2 := by rfl
      simpa [hidx] using h
    have hvs0 : (entryVals fn_ringbuf_write_hdr
        [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 16), Val.Vint (Wrd.repr 32 3)])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have hvs1 : (entryVals fn_ringbuf_write_hdr
        [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 16), Val.Vint (Wrd.repr 32 3)])[1]? =
        some (some (Val.Vint (Wrd.repr 32 16))) := by rfl
    have hvs2 : (entryVals fn_ringbuf_write_hdr
        [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 16), Val.Vint (Wrd.repr 32 3)])[2]? =
        some (some (Val.Vint (Wrd.repr 32 3))) := by rfl
    have harg_hdr : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 373585 T15) T15) (Val.Vptr b ofs) :=
      ev_frame hL.frame hget_hdr (by decide) (by rfl) (by rfl) (by rfl) hvs0
    have harg_size : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 20591772 T0) T0) (Val.Vint (Wrd.repr 32 16)) :=
      ev_frame hL.frame hget_size (by decide) (by rfl) (by rfl) (by rfl) hvs1
    have harg_goff : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 85083808793 T0) T0) (Val.Vint (Wrd.repr 32 3)) :=
      ev_frame hL.frame hget_goff (by decide) (by rfl) (by rfl) (by rfl) hvs2
    -- `new_len = size | (1 << 31)`
    have hsh31 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oshl (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T0)
          (Expr.Eval (Val.Vint (Wrd.repr 32 31)) T7) T0) (Val.Vint (Wrd.repr 32 2147483648)) :=
      ev_binop (ev_val _ _) (ev_val _ _) (shl31 m₂)
    have hor : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oor (.Evalof (.Evar 20591772 T0) T0)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T0)
            (Expr.Eval (Val.Vint (Wrd.repr 32 31)) T7) T0) T0)
        (Val.Vint (Wrd.repr 32 2147483664)) :=
      ev_binop harg_size hsh31 (or_busy m₂)
    csp_steps
    csp_set
    intro m1 hL1
    -- store 1: hdr->len = new_len (offset 0)
    have hu1 : Mem.UnchangedOn (fun b' _ => b' < m.nextblock) m m1 := frame_mem e m m1 _ hL1
    have hget_hdr1 : e.get 373585 = some (m.nextblock + 0, T15) := by
      have h := hL1.get (x := 373585) (ty := T15) (by decide) (by rfl) (by rfl)
      change e.get 373585 = some (m.nextblock + 0, T15) at h
      exact h
    have harg_hdr1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (.Evalof (.Evar 373585 T15) T15) (Val.Vptr b ofs) :=
      ev_frame hL1.frame hget_hdr1 (by decide) (by rfl) (by rfl) (by rfl) hvs0
    have hd1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg_hdr1
      · rfl
      · rfl
      · rfl
    have hlv_all : ∀ (fid : Ident) (ft : CType) (boat : Int)
        (hoff : fieldOffset (globalenvC p).genvCenv fid
          [Member.Member_plain 357269 T0, Member.Member_plain 85083808793 T0] =
          .OK (boat, Bitfield.Full)),
        Cstrategy.EvalSimpleLvalue (globalenvC p) e m1
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) fid ft) b
          (Ptrofs.add ofs (Ptrofs.repr boat)) .Full := by
      intro fid ft boat hoff
      apply lv_field
      · exact hd1
      · rfl
      · exact co_ok
      · exact hoff
    have hnewE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m1
        (.Evalof (.Evar 5993995568023 T0) T0) (Val.Vint (Wrd.repr 32 2147483664)) := by
      have hget_nl : e.get 5993995568023 = some (m.nextblock + 3, T0) := by
        have h := hL1.get (x := 5993995568023) (ty := T0) (by decide) (by rfl) (by rfl)
        change e.get 5993995568023 = some (m.nextblock + 3, T0) at h
        exact h
      have hvs_nl : (((entryVals fn_ringbuf_write_hdr
          [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 16), Val.Vint (Wrd.repr 32 3)]).set
          (idx fn_ringbuf_write_hdr 5993995568023)
          (some (Val.loadResult MemoryChunk.Mint32 (Val.Vint (Wrd.repr 32 2147483664))))))[idx fn_ringbuf_write_hdr 5993995568023]? =
          some (some (Val.Vint (Wrd.repr 32 2147483664))) := by
        rw [show idx fn_ringbuf_write_hdr 5993995568023 = 3 from rfl]
        rw [List.getElem?_set_self]
        · rfl
        · have hl : (entryVals fn_ringbuf_write_hdr
              [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 16), Val.Vint (Wrd.repr 32 3)]).length = 4 := by
            simp only [entryVals, fn_ringbuf_write_hdr]
            rfl
          rw [hl]; decide
      exact ev_frame hL1.frame hget_nl (by decide) (by rfl) (by rfl) (by rfl) hvs_nl
    -- store 1 through the field at offset 0
    have hlv1_0 := hlv_all 357269 T0 0 field_len_off
    rw [ptrofs_add_zero] at hlv1_0
    have hva1 : Mem.validAccess m1 .Mint32 b (Ptrofs.unsigned ofs) .Writable = true := by
      have h := hvalen
      simp only [Mem.validAccess] at h ⊢
      rw [Bool.and_eq_true] at h ⊢
      refine ⟨?_, h.2⟩
      rw [LibMem.rangePerm_iff]
      intro o h1 h2
      have hmp := (LibMem.rangePerm_iff m b .Cur .Writable _ _).1 h.1 o h1 h2
      have h2' := hu1.perm b o .Cur .Writable (by exact hbnd) hbval
      rw [← h2']
      exact hmp
    obtain ⟨m2, hst2⟩ := LibMem.store_exists_of_validAccess hva1
      (Val.Vint (Wrd.repr 32 2147483664))
    have hcast : semCast (Val.Vint (Wrd.repr 32 2147483664)) T0 T0 m1 =
        some (Val.Vint (Wrd.repr 32 2147483664)) := cast_u32 m1 _
    have hstorev : Mem.storev .Mint32 m1 (Val.Vptr b ofs)
        (Val.Vint (Wrd.repr 32 2147483664)) = some m2 := by
      simpa [Mem.storev] using hst2
    have hasg : AssignLoc (globalenvC p) T0 m1 b ofs .Full
        (Val.Vint (Wrd.repr 32 2147483664)) E0 m2 (Val.Vint (Wrd.repr 32 2147483664)) := by
      apply AssignLoc.assign_loc_value
      · rfl
      · rfl
      · exact hstorev
    have hfind1 : Exec.findRedex .RV
        (Expr.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 357269 T0)
          (.Evalof (.Evar 5993995568023 T0) T0) T0) =
        some ((fun x => x), Expr.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 357269 T0)
          (.Evalof (.Evar 5993995568023 T0) T0) T0) := rfl
    apply wp_det det_val_do
    apply wp_det det_skip_seq
    apply wp_det det_seq
    apply wp_det det_do
    apply wp_assign_at (a := Expr.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 357269 T0)
          (.Evalof (.Evar 5993995568023 T0) T0) T0) (C := fun x => x)
      (l := .Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 357269 T0)
      (r := .Evalof (.Evar 5993995568023 T0) T0) (ty := T0)
      (b := b) (ofs := ofs) (bf := .Full)
      (v := Val.Vint (Wrd.repr 32 2147483664)) (v1 := Val.Vint (Wrd.repr 32 2147483664))
      (m' := m2) (v' := Val.Vint (Wrd.repr 32 2147483664))
      (Q := hdrWriteSpec.Post x [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 16), Val.Vint (Wrd.repr 32 3)] m)
      (n := n) (t := E0)
      (k := (Cont.Kseq ((Statement.Sdo
        ((((((Expr.Evar 373585 T15).Evalof T15).Ederef T14).Evalof T14).Efield 85083808793 T0).Eassign
          ((Expr.Evar 85083808793 T0).Evalof T0) T0)).Ssequence
        (Statement.Sreturn (some ((Expr.Evar 5993995568023 T0).Evalof T0)))) Cont.Kstop).Kdo)
      (e := e) (f := fn_ringbuf_write_hdr)
    · exact hfind1
    · exact hlv1_0
    · exact hnewE
    · exact hcast
    · exact hasg
    · rfl
    · rfl
    · have hpos : 1 ≤ b := by
        have h := hvalen
        simp only [Mem.validAccess, Bool.and_eq_true] at h
        have hsize : 0 < MemoryChunk.Mint32.size := by decide
        exact hflat.1.block_pos_of_perm (Mem.rangePerm_first (by omega) h.1)
      have hlt : b < m.nextblock := of_decide_eq_true (by simpa [Mem.validBlock] using hbval)
      have hL2 : Loc (globalenvC p) fn_ringbuf_write_hdr e m
          (fun b' o' => (fun _ _ => False) b' o' ∨ b' = b ∧ Ptrofs.unsigned ofs ≤ o' ∧
            o' < Ptrofs.unsigned ofs + MemoryChunk.Mint32.size) m2 _ :=
        loc_store_caller hL1 hst2 hpos hlt
      csp_steps
      -- store 2: hdr->pg_off = pg_off (offset 4)
      have hget_hdr2 : e.get 373585 = some (m.nextblock + 0, T15) := by
        have h := hL2.get (x := 373585) (ty := T15) (by decide) (by rfl) (by rfl)
        change e.get 373585 = some (m.nextblock + 0, T15) at h
        exact h
      have harg_hdr2 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Evar 373585 T15) T15) (Val.Vptr b ofs) :=
        ev_frame hL2.frame hget_hdr2 (by decide) (by rfl) (by rfl) (by rfl) hvs0
      have hd2 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) (Val.Vptr b ofs) := by
        apply ev_copy
        · apply lv_deref; exact harg_hdr2
        · rfl
        · rfl
        · rfl
      have hgoffE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Evar 85083808793 T0) T0) (Val.Vint (Wrd.repr 32 3)) :=
        ev_frame hL2.frame (by
          have h := hL2.get (x := 85083808793) (ty := T0) (by decide) (by rfl) (by rfl)
          change e.get 85083808793 = some (m.nextblock + 2, T0) at h
          exact h) (by decide) (by rfl) (by rfl) (by rfl) hvs2
      have hlv2_4 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m2
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 85083808793 T0) b
          (Ptrofs.add ofs (Ptrofs.repr 4)) .Full := by
        apply lv_field
        · exact hd2
        · rfl
        · exact co_ok
        · exact field_goff_off
      have hva2 : Mem.validAccess m2 .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4)))
          .Writable = true := by
        have h := hvago
        simp only [Mem.validAccess] at h ⊢
        rw [Bool.and_eq_true] at h ⊢
        refine ⟨?_, h.2⟩
        rw [LibMem.rangePerm_iff]
        intro o h1 h2
        have hmp := (LibMem.rangePerm_iff m b .Cur .Writable _ _).1 h.1 o h1 h2
        have h2' : Mem.perm m1 b o .Cur .Writable = Mem.perm m b o .Cur .Writable :=
          (hu1.perm b o .Cur .Writable (by exact hbnd) hbval).symm
        have h3' : Mem.perm m2 b o .Cur .Writable = Mem.perm m1 b o .Cur .Writable := by
          rw [Mem.perm_store hst2]
        rw [h3', h2']
        exact hmp
      obtain ⟨m3, hst3⟩ := LibMem.store_exists_of_validAccess hva2
        (Val.Vint (Wrd.repr 32 3))
      have hcast3 : semCast (Val.Vint (Wrd.repr 32 3)) T0 T0 m2 =
          some (Val.Vint (Wrd.repr 32 3)) := cast_u32 m2 _
      have hstorev3 : Mem.storev .Mint32 m2 (Val.Vptr b (Ptrofs.add ofs (Ptrofs.repr 4)))
          (Val.Vint (Wrd.repr 32 3)) = some m3 := by
        simpa [Mem.storev] using hst3
      have hasg3 : AssignLoc (globalenvC p) T0 m2 b (Ptrofs.add ofs (Ptrofs.repr 4))
          .Full (Val.Vint (Wrd.repr 32 3)) E0 m3 (Val.Vint (Wrd.repr 32 3)) := by
        apply AssignLoc.assign_loc_value
        · rfl
        · rfl
        · exact hstorev3
      have hfind3 : Exec.findRedex .RV
          (Expr.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 85083808793 T0)
            (.Evalof (.Evar 85083808793 T0) T0) T0) =
          some ((fun x => x), Expr.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 85083808793 T0)
            (.Evalof (.Evar 85083808793 T0) T0) T0) := rfl
      apply wp_assign_at (a := Expr.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 85083808793 T0)
            (.Evalof (.Evar 85083808793 T0) T0) T0) (C := fun x => x)
        (l := .Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 85083808793 T0)
        (r := .Evalof (.Evar 85083808793 T0) T0) (ty := T0)
        (b := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 4)) (bf := .Full)
        (v := Val.Vint (Wrd.repr 32 3)) (v1 := Val.Vint (Wrd.repr 32 3))
        (m' := m3) (v' := Val.Vint (Wrd.repr 32 3))
        (Q := hdrWriteSpec.Post x [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 16), Val.Vint (Wrd.repr 32 3)] m)
        (n := n) (t := E0) (k := (Cont.Kseq (Statement.Sreturn (some ((Expr.Evar 5993995568023 T0).Evalof T0))) Cont.Kstop).Kdo)
        (e := e) (f := fn_ringbuf_write_hdr)
      · exact hfind3
      · exact hlv2_4
      · exact hgoffE
      · exact hcast3
      · exact hasg3
      · rfl
      · rfl
      · csp_steps
        have hL3 := loc_store_caller hL2 hst3 hpos hlt
        have hget_nl : e.get 5993995568023 = some (m.nextblock + 3, T0) := by
          have h := hL2.get (x := 5993995568023) (ty := T0) (by decide) (by rfl) (by rfl)
          change e.get 5993995568023 = some (m.nextblock + 3, T0) at h
          exact h
        have hvs_nl : (((entryVals fn_ringbuf_write_hdr
            [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 16), Val.Vint (Wrd.repr 32 3)]).set
            (idx fn_ringbuf_write_hdr 5993995568023)
            (some (Val.loadResult MemoryChunk.Mint32 (Val.Vint (Wrd.repr 32 2147483664))))))[idx fn_ringbuf_write_hdr 5993995568023]? =
            some (some (Val.Vint (Wrd.repr 32 2147483664))) := by
          rw [show idx fn_ringbuf_write_hdr 5993995568023 = 3 from rfl]
          rw [List.getElem?_set_self]
          · rfl
          · have hl : (entryVals fn_ringbuf_write_hdr
                [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 16), Val.Vint (Wrd.repr 32 3)]).length = 4 := by
              simp only [entryVals, fn_ringbuf_write_hdr]
              rfl
            rw [hl]; decide
        have hnlE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m3
            (.Evalof (.Evar 5993995568023 T0) T0) (Val.Vint (Wrd.repr 32 2147483664)) :=
          ev_frame hL3.frame hget_nl (by decide) (by rfl) (by rfl) (by rfl) hvs_nl
        apply wp_simple (r := .Evalof (.Evar 5993995568023 T0) T0)
          (v := Val.Vint (Wrd.repr 32 2147483664))
        · rfl
        · intro _ _ h; cases h
        · exact hnlE
        csp_ret
        intro mf h1 h2
        refine ⟨rfl, rfl, b, ofs, ?_, ?_⟩
        · have hload : Mem.load .Mint32 m2 b (Ptrofs.unsigned ofs) =
              some (Val.Vint (Wrd.repr 32 2147483664)) := by
            have h := Mem.load_store_same (chunk := .Mint32) (m := m1) (m' := m2)
              (b := b) (ofs := Ptrofs.unsigned ofs)
              (v := Val.Vint (Wrd.repr 32 2147483664)) hpos hst2
            simpa [Val.loadResult] using h
          have hload3 : Mem.load .Mint32 m3 b (Ptrofs.unsigned ofs) =
              some (Val.Vint (Wrd.repr 32 2147483664)) :=
            Mem.load_store_other (storeChunk := .Mint32) (loadChunk := .Mint32)
              (m := m2) (m' := m3) hpos hst3 hload (by
                right; left
                rw [hofs4]
                have hsz : MemoryChunk.Mint32.size = 4 := rfl
                omega)
          have hb3 : Mem.validBlock m3 b = true := by
            rw [Mem.validBlock_store hst3, Mem.validBlock_store hst2]
            exact Mem.validBlock_unchangedOn hu1 hbval
          exact Mem.load_unchangedOn h2 hb3 (fun o _ _ => hbnd) hload3
        · have hload3 : Mem.load .Mint32 m3 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4))) =
              some (Val.Vint (Wrd.repr 32 3)) := by
            have h := Mem.load_store_same (chunk := .Mint32) (m := m2) (m' := m3)
              (b := b) (ofs := (Ptrofs.add ofs (Ptrofs.repr 4)).unsigned)
              (v := Val.Vint (Wrd.repr 32 3)) hpos hst3
            simpa [Val.loadResult] using h
          have hb3 : Mem.validBlock m3 b = true := by
            rw [Mem.validBlock_store hst3, Mem.validBlock_store hst2]
            exact Mem.validBlock_unchangedOn hu1 hbval
          exact Mem.load_unchangedOn h2 hb3 (fun o _ _ => hbnd) hload3


theorem hdrWrite_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_ringbuf_write_hdr)
      (hdrWriteSpec.full (globalenvC p) (CFundef.Internal fn_ringbuf_write_hdr)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (hdrWrite_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem hdrWrite_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "ringbuf_write_hdr" hdrWriteSpec.Pre hdrWriteSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (hdrWrite_specOK S hS)

theorem hdrWrite_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "ringbuf_write_hdr" hdrWriteSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (hdrWrite_specOK S hS)

end Klean.RingbufHdrWrite
