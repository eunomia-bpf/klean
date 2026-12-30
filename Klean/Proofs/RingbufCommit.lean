import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Testing.RingbufCommitSrc
import Klean.Testing.RingbufCommitProg

/-!
WP proof for the unmodified kernel helper extract `c/kernel/ringbuf_commit_len.c`
(`bpf_ringbuf_commit` header finalization from `kernel/bpf/ringbuf.c`): clears
the `BUSY` bit of `hdr->len`, sets `DISCARD` when discarding, stores the final
length back into `hdr->len`, and returns it.

Spec: `hdr->len = 0x80000010`, `discard = 1`; the call stores `0x40000010`
at `hdr->len` and returns `0x40000010`.
-/
namespace Klean.RingbufCommit

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.RingbufCommitSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.RingbufCommit.p

theorem wf : VerifierWF.Wf Klean.Testing.RingbufCommitSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

def co1 : Composite :=
  { coSu := StructOrUnion.Struct,
    coMembers := [Member.Member_plain 357269 T0, Member.Member_plain 85083808793 T0],
    coAttr := noattr, coSizeof := 8, coAlignof := 4, coRank := 0 }

theorem p_ce : p.progCompEnv = PTree.set 1764209875132809405347198539 co1 PTree.empty := by
  unfold p Klean.Testing.RingbufCommit.p Klean.Testing.RingbufCommitSrc.types
  rfl

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.RingbufCommit.p Klean.Testing.RingbufCommitSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.RingbufCommit.p Klean.Testing.RingbufCommitSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_ringbuf_commit_len") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_bpf_ringbuf_commit_len) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_ringbuf_commit_len") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_bpf_ringbuf_commit_len := by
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

theorem ptrofs_add_zero (ofs : Ptrofs) : Ptrofs.add ofs (Ptrofs.repr 0) = ofs := by
  rw [show Ptrofs.repr 0 = 0#64 from rfl]
  simp [Ptrofs.add, Wrd.add]

theorem frame_mem {f : Function} (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (hL : Loc (globalenvC p) f e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k pr hP hv => h.perm b o k pr ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩

/-- `1u << 31` as a 32-bit word. -/
theorem shl31 (b : Block) (ofs : Ptrofs) (m : Mem) :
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

/-- `1u << 30` as a 32-bit word. -/
theorem cast_u32 (m : Mem) (v : Wrd 32) :
    semCast (Val.Vint v) T0 T0 m = some (Val.Vint v) := by
  unfold semCast classifyCast
  simp only [T0, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  have h2 : ((CType.Tint Intsize.I32 Signedness.Unsigned noattr == CType.Tvoid) = true) = false := by decide
  simp [h1, h2, castIntInt]

theorem xor_busy (m : Mem) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oxor
      (Val.Vint (Wrd.repr 32 2147483664)) T0
      (Val.Vint (Wrd.repr 32 2147483648)) T0 m =
      some (Val.Vint (Wrd.repr 32 16)) := by
  unfold semBinaryOperation semXor semBinarith
  simp only [classifyBinarith, binarithType, semCast, classifyCast, T0, T7,
    CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  have h2 : ((CType.Tint Intsize.I32 Signedness.Unsigned noattr == CType.Tvoid) = true) = false := by decide
  simp [h1, h2, castIntInt]
  have hv : Wrd.xor (Wrd.repr 32 2147483664) (Wrd.repr 32 2147483648) = Wrd.repr 32 16 := by decide
  simp only [hv]

/-- Spec: `hdr->len = 0x80000010`, `discard = 1`; the call stores
`0x40000010` at `hdr->len` and returns `0x40000010`. -/
def commitSpec : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 1)] ∧ b < m.nextblock ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned ofs) = some (Val.Vint (Wrd.repr 32 2147483664)) ∧
      Mem.validAccess m .Mint32 b (Ptrofs.unsigned ofs) .Writable = true
  Post := fun _ _ _ t v m' => t = E0 ∧ v = Val.Vint (Wrd.repr 32 1073741840) ∧
    ∃ b ofs, Mem.load .Mint32 m' b (Ptrofs.unsigned ofs) = some (Val.Vint (Wrd.repr 32 1073741840))

theorem commit_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, commitSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_bpf_ringbuf_commit_len) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (commitSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_bpf_ringbuf_commit_len) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hlen, hwritable⟩
  subst hargs
  apply wp_entry_loc (f := fn_bpf_ringbuf_commit_len)
  · show entryCheck (globalenvC p).genvCenv fn_bpf_ringbuf_commit_len = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_bpf_ringbuf_commit_len = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_bpf_ringbuf_commit_len
    have hu := frame_mem e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hlen₂ : Mem.load .Mint32 m₂ b (Ptrofs.unsigned ofs) = some (Val.Vint (Wrd.repr 32 2147483664)) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hlen
    have hva : Mem.validAccess m₂ .Mint32 b (Ptrofs.unsigned ofs) .Writable = true := by
      have h := hwritable
      simp only [Mem.validAccess] at h ⊢
      rw [Bool.and_eq_true] at h ⊢
      refine ⟨?_, h.2⟩
      rw [LibMem.rangePerm_iff]
      intro o h1 h2
      have hp := hu.perm b o .Cur .Writable (by exact hbnd) hbval
      rw [← hp]
      exact (LibMem.rangePerm_iff m b .Cur .Writable _ _).1 h.1 o h1 h2
    -- parameter `hdr`
    have hget0 : e.get 373585 = some (m.nextblock + 0, T15) := by
      have h := hL.get (x := 373585) (ty := T15) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_bpf_ringbuf_commit_len 373585 = 0 := by rfl
      simpa [hidx] using h
    have hvs0 : (entryVals fn_bpf_ringbuf_commit_len
        [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 1)])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have harg0 := ev_frame hL.frame hget0 (by decide) (by rfl) (by rfl) (by rfl) hvs0
    -- `&hdr->len`
    have hd0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg0
      · rfl
      · rfl
      · rfl
    have hl0 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
        (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14)
          357269 T0) b (Ptrofs.add ofs (Ptrofs.repr 0)) .Full := by
      apply lv_field
      · exact hd0
      · rfl
      · exact co_ok
      · exact field_len_off
    rw [ptrofs_add_zero] at hl0
    have hlenE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14)
          357269 T0) T0) (Val.Vint (Wrd.repr 32 2147483664)) :=
      ev_load hl0 rfl rfl rfl (by simpa [Mem.loadv] using hlen₂)
    -- `new_len = hdr->len ^ (1u << 31)`
    have hsh31 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oshl (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T0)
          (Expr.Eval (Val.Vint (Wrd.repr 32 31)) T7) T0) (Val.Vint (Wrd.repr 32 2147483648)) :=
      ev_binop (ev_val _ _) (ev_val _ _) (shl31 b ofs m₂)
    have hxor : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oxor
          (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 357269 T0) T0)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T0)
            (Expr.Eval (Val.Vint (Wrd.repr 32 31)) T7) T0) T0)
        (Val.Vint (Wrd.repr 32 16)) :=
      ev_binop hlenE hsh31 (xor_busy m₂)
    csp_steps
    csp_set
    intro m1 hL1
    csp_steps
    csp_simple
    apply wp_val_if (boolVal_int (x := 1) (sg := Signedness.Signed) (a := noattr) (m := m1)
      ⟨by decide, by decide⟩)
    · intro hb
      apply wp_det det_do
      csp_assignop
      intro m2 hL2
      have hval : (Wrd.repr 32 16).or ((Wrd.repr 32 1).shl (Wrd.repr 32 30)) =
          Wrd.repr 32 1073741840 := by decide
      apply wp_det det_val_do
      apply wp_det det_skip_seq
      apply wp_det det_seq
      apply wp_det det_do
      have hget0_2 : e.get 373585 = some (m.nextblock + 0, T15) := by
        have h := hL2.get (x := 373585) (ty := T15) (by decide) (by rfl) (by rfl)
        change e.get 373585 = some (m.nextblock + 0, T15) at h
        exact h
      have hvs0_2 : (entryVals fn_bpf_ringbuf_commit_len
          [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 1)])[0]? =
          some (some (Val.Vptr b ofs)) := by rfl
      have harg0_2 := ev_frame hL2.frame hget0_2 (by decide) (by rfl) (by rfl) (by rfl) hvs0_2
      have hd0_2 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) (Val.Vptr b ofs) := by
        apply ev_copy
        · apply lv_deref; exact harg0_2
        · rfl
        · rfl
        · rfl
      have hl0_2 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m2
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14)
            357269 T0) b (Ptrofs.add ofs (Ptrofs.repr 0)) .Full := by
        apply lv_field
        · exact hd0_2
        · rfl
        · exact co_ok
        · exact field_len_off
      have hget_nl : e.get 5993995568023 = some (m.nextblock + 2, T0) := by
        have h := hL2.get (x := 5993995568023) (ty := T0) (by decide) (by rfl) (by rfl)
        change e.get 5993995568023 = some (m.nextblock + 2, T0) at h
        exact h
      have hvs_nl : ((((entryVals fn_bpf_ringbuf_commit_len
          [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 1)]).set (idx fn_bpf_ringbuf_commit_len 5993995568023)
          (some (Val.loadResult MemoryChunk.Mint32 (Val.Vint (Wrd.repr 32 16))))).set
          (idx fn_bpf_ringbuf_commit_len 5993995568023)
          (some (Val.loadResult MemoryChunk.Mint32 (Val.Vint (Wrd.repr 32 1073741840))))))[idx fn_bpf_ringbuf_commit_len 5993995568023]? =
          some (some (Val.Vint (Wrd.repr 32 1073741840))) := by
        have hl : (entryVals fn_bpf_ringbuf_commit_len
            [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 1)]).length = 3 := by
          simp only [entryVals, fn_bpf_ringbuf_commit_len]
          rfl
        rw [show idx fn_bpf_ringbuf_commit_len 5993995568023 = 2 from rfl]
        rw [List.getElem?_set_self]
        · rfl
        · rw [List.length_set, hl]; decide
      have hnlE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m2
          (.Evalof (.Evar 5993995568023 T0) T0) (Val.Vint (Wrd.repr 32 1073741840)) :=
        ev_frame hL2.frame hget_nl (by decide) (by rfl) (by rfl) (by rfl) hvs_nl
      -- valid access at m2 (caller block unchanged between all locals stores)
      have huc : Mem.UnchangedOn (fun b' _ => b' < m.nextblock) m m₂ := hu
      have huc2 : Mem.UnchangedOn (fun b' _ => b' < m.nextblock) m m2 := frame_mem e m m2 _ hL2
      have hva2 : Mem.validAccess m2 .Mint32 b (Ptrofs.unsigned ofs) .Writable = true := by
        have h := hwritable
        simp only [Mem.validAccess] at h ⊢
        rw [Bool.and_eq_true] at h ⊢
        refine ⟨?_, h.2⟩
        rw [LibMem.rangePerm_iff]
        intro o h1 h2
        have hmp := (LibMem.rangePerm_iff m b .Cur .Writable _ _).1 h.1 o h1 h2
        have h2' := huc2.perm b o .Cur .Writable (by exact hbnd) hbval
        rw [← h2']
        exact hmp
      have hex := LibMem.store_exists_of_validAccess hva2 (Val.Vint (Wrd.repr 32 1073741840))
      obtain ⟨m', hst⟩ := hex
      have hcast : semCast (Val.Vint (Wrd.repr 32 1073741840)) T0 T0 m2 =
          some (Val.Vint (Wrd.repr 32 1073741840)) := by
        unfold semCast classifyCast
        simp only [typeconv, T0, CType.removeAttributes, CType.changeAttributes,
          noattr, Archi.ptr64]
        simp only [castIntInt]
        simp
      have hstorev : Mem.storev .Mint32 m2 (Val.Vptr b (Ptrofs.add ofs (Ptrofs.repr 0)))
          (Val.Vint (Wrd.repr 32 1073741840)) = some m' := by
        simpa [Mem.storev, ptrofs_add_zero] using hst
      have hasg : AssignLoc (globalenvC p) T0 m2 b (Ptrofs.add ofs (Ptrofs.repr 0))
          .Full (Val.Vint (Wrd.repr 32 1073741840)) E0 m' (Val.Vint (Wrd.repr 32 1073741840)) := by
        apply AssignLoc.assign_loc_value
        · rfl
        · rfl
        · exact hstorev
      have hfind : Exec.findRedex .RV
          (Expr.Eassign
            (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 357269 T0)
            (.Evalof (.Evar 5993995568023 T0) T0) T0) =
          some ((fun x => x), Expr.Eassign
            (.Efield (.Evalof (.Ederef (.Evalof (.Evar 373585 T15) T15) T14) T14) 357269 T0)
            (.Evalof (.Evar 5993995568023 T0) T0) T0) := rfl
      apply wp_assign_at (C := fun x => x)
        (b := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 0)) (bf := .Full)
        (v := Val.Vint (Wrd.repr 32 1073741840)) (v1 := Val.Vint (Wrd.repr 32 1073741840))
        (m' := m') (v' := Val.Vint (Wrd.repr 32 1073741840))
        (Q := commitSpec.Post x [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 1)] m)
        (n := n) (t := E0)
        (k := (Cont.Kseq (Statement.Sreturn (some (.Evalof (.Evar 5993995568023 T0) T0))) Cont.Kstop).Kdo)
        (e := e) (f := fn_bpf_ringbuf_commit_len)
      · exact hfind
      · exact hl0_2
      · exact hnlE
      · exact hcast
      · exact hasg
      · rfl
      · rfl
      · have hpos : 1 ≤ b := by
          have h := hwritable
          simp only [Mem.validAccess, Bool.and_eq_true] at h
          have hsize : 0 < MemoryChunk.Mint32.size := by decide
          exact hflat.1.block_pos_of_perm (Mem.rangePerm_first (by omega) h.1)
        csp_steps
        have hloc3 := loc_store_caller hL2 hst hpos hbnd
        have hnlE3 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m'
            (.Evalof (.Evar 5993995568023 T0) T0) (Val.Vint (Wrd.repr 32 1073741840)) :=
          ev_frame hloc3.frame hget_nl (by decide) (by rfl) (by rfl) (by rfl) hvs_nl
        apply wp_simple (r := .Evalof (.Evar 5993995568023 T0) T0) (v := Val.Vint (Wrd.repr 32 1073741840))
        · rfl
        · intro _ _ h; cases h
        · exact hnlE3
        csp_ret
        intro mf h1 h2
        refine ⟨rfl, rfl, b, ofs, ?_⟩
        have hload : Mem.load .Mint32 m' b (Ptrofs.unsigned ofs) =
            some (Val.Vint (Wrd.repr 32 1073741840)) := by
          have h := Mem.load_store_same (chunk := .Mint32) (m := m2) (m' := m')
            (b := b) (ofs := Ptrofs.unsigned ofs)
            (v := Val.Vint (Wrd.repr 32 1073741840)) hpos hst
          simpa [Val.loadResult] using h
        have hb' : Mem.validBlock m' b = true := by
          rw [Mem.validBlock_store hst]
          exact Mem.validBlock_unchangedOn huc2 hbval
        exact Mem.load_unchangedOn h2 hb' (fun o _ _ => hbnd) hload
    · intro hb; exact absurd hb (by decide)

theorem commit_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_bpf_ringbuf_commit_len)
      (commitSpec.full (globalenvC p) (CFundef.Internal fn_bpf_ringbuf_commit_len)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (commit_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem commit_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "bpf_ringbuf_commit_len" commitSpec.Pre commitSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (commit_specOK S hS)

theorem commit_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "bpf_ringbuf_commit_len" commitSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (commit_specOK S hS)

end Klean.RingbufCommit
