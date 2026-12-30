import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Testing.DynptrAdvSrc
import Klean.Testing.DynptrAdvProg

/-!
WP proof for the unmodified kernel helper extract `c/kernel/dynptr_adv.c`
(`bpf_dynptr_advance_offset` from `kernel/bpf/helpers.c`, non-file path):
the 32-bit `offset` field of `struct bpf_dynptr_kern` advances by `off`.

Spec: `ptr->offset = 1`, `off = 4`; the call stores `5` at `ptr->offset`
and returns void.
-/
namespace Klean.DynptrAdv

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.DynptrAdvSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.DynptrAdv.p

theorem wf : VerifierWF.Wf Klean.Testing.DynptrAdvSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

def co1 : Composite :=
  { coSu := StructOrUnion.Struct,
    coMembers := [Member.Member_plain 19518093 T1, Member.Member_plain 20591772 T2,
      Member.Member_plain 100100273112 T2],
    coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 }

theorem p_ce : p.progCompEnv = PTree.set 1691052651032045018074904139 co1 PTree.empty := by
  unfold p Klean.Testing.DynptrAdv.p Klean.Testing.DynptrAdvSrc.types
  rfl

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.DynptrAdv.p Klean.Testing.DynptrAdvSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.DynptrAdv.p Klean.Testing.DynptrAdvSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_dynptr_advance_offset_bits") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_bpf_dynptr_advance_offset_bits) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_dynptr_advance_offset_bits") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_bpf_dynptr_advance_offset_bits := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

theorem co_ok : (globalenvC p).genvCenv.get 1691052651032045018074904139 = some co1 := by
  show p.progCompEnv.get _ = _
  rw [p_ce]
  simp only [PTree.get_set_same (by decide : 1 ≤ (1691052651032045018074904139 : Positive))]

theorem field_offset_off : fieldOffset (globalenvC p).genvCenv 100100273112
    [Member.Member_plain 19518093 T1, Member.Member_plain 20591772 T2,
      Member.Member_plain 100100273112 T2] =
    .OK (12, Bitfield.Full) := by rfl

theorem frame_mem {f : Function} (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (hL : Loc (globalenvC p) f e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k pr hP hv => h.perm b o k pr ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩

theorem add_long (b : Block) (ofs : Ptrofs) (m : Mem) :
    semBinaryOperation (globalenvC p).genvCenv BinaryOperation.Oadd
      (Val.Vint (Wrd.repr 32 1)) T2 (Val.Vlong (Wrd.repr 64 4)) T3 m =
      some (Val.Vlong (Wrd.repr 64 5)) := by
  unfold semBinaryOperation semAdd semBinarith
  simp only [classifyAdd, typeconv, T2, T3, T0, CType.removeAttributes, CType.changeAttributes,
    noattr]
  simp only [classifyBinarith, binarithType, semCast, classifyCast, T2, T3, T0,
    CType.removeAttributes, CType.changeAttributes, noattr, castIntLong, Wrd.unsigned]
  have ha : Archi.ptr64 = true := rfl
  rw [ha]
  simp only [ite_true, Wrd.add]
  rw [show (BitVec.toNat (Wrd.repr 32 1) : Int) = 1 from by decide]
  rw [show Wrd.repr 64 1 + Wrd.repr 64 4 = Wrd.repr 64 5 from by decide]

theorem cast_long_int (m : Mem) :
    semCast (Val.Vlong (Wrd.repr 64 5)) T3 T2 m = some (Val.Vint (Wrd.repr 32 5)) := by
  unfold semCast classifyCast
  simp only [typeconv, T2, T3, CType.removeAttributes, CType.changeAttributes, noattr, Archi.ptr64]
  have h1 : ((Intsize.I32 == Intsize.IBool) = true) = false := by decide
  simp only [h1, Bool.false_eq_true, ite_false, castIntInt, Wrd.repr, Wrd.unsigned]
  have hlt : ((BitVec.ofInt 64 5).toNat : Int) = 5 := by decide
  rw [hlt]

/-- Spec: `ptr->offset = 1`, `off = 4`; the call stores `5`. -/
def advSpec : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs, Val.Vlong (Wrd.repr 64 4)] ∧ b < m.nextblock ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 12))) =
        some (Val.Vint (Wrd.repr 32 1)) ∧
      Mem.validAccess m .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 12)))
        .Writable = true
  Post := fun _ _ _ t v m' => t = E0 ∧ v = Val.Vundef ∧
    ∃ b ofs, Mem.load .Mint32 m' b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 12))) =
      some (Val.Vint (Wrd.repr 32 5))

theorem adv_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, advSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_bpf_dynptr_advance_offset_bits) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (advSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_bpf_dynptr_advance_offset_bits) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hoff, hwritable⟩
  subst hargs
  apply wp_entry_loc (f := fn_bpf_dynptr_advance_offset_bits)
  · show entryCheck (globalenvC p).genvCenv fn_bpf_dynptr_advance_offset_bits = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_bpf_dynptr_advance_offset_bits = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_bpf_dynptr_advance_offset_bits
    have hu := frame_mem e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hoff₂ : Mem.load .Mint32 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 12))) =
        some (Val.Vint (Wrd.repr 32 1)) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hoff
    have hva : Mem.validAccess m₂ .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 12)))
        .Writable = true := by
      have h := hwritable
      simp only [Mem.validAccess] at h ⊢
      rw [Bool.and_eq_true] at h ⊢
      refine ⟨?_, h.2⟩
      rw [LibMem.rangePerm_iff]
      intro o h1 h2
      have hp := hu.perm b o .Cur .Writable (by exact hbnd) hbval
      rw [← hp]
      exact (LibMem.rangePerm_iff m b .Cur .Writable _ _).1 h.1 o h1 h2
    -- parameters
    have hget0 : e.get 374617 = some (m.nextblock + 0, T15) := by
      have h := hL.get (x := 374617) (ty := T15) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_bpf_dynptr_advance_offset_bits 374617 = 0 := by rfl
      simpa [hidx] using h
    have hget1 : e.get 324568 = some (m.nextblock + 1, T3) := by
      have h := hL.get (x := 324568) (ty := T3) (by decide) (by rfl) (by rfl)
      have hidx : idx fn_bpf_dynptr_advance_offset_bits 324568 = 1 := by rfl
      simpa [hidx] using h
    have hvs0 : (entryVals fn_bpf_dynptr_advance_offset_bits
        [Val.Vptr b ofs, Val.Vlong (Wrd.repr 64 4)])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have hvs1 : (entryVals fn_bpf_dynptr_advance_offset_bits
        [Val.Vptr b ofs, Val.Vlong (Wrd.repr 64 4)])[1]? =
        some (some (Val.Vlong (Wrd.repr 64 4))) := by rfl
    have harg0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 374617 T15) T15) (Val.Vptr b ofs) :=
      ev_frame hL.frame hget0 (by decide) (by rfl) (by rfl) (by rfl) hvs0
    have harg1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 324568 T3) T3) (Val.Vlong (Wrd.repr 64 4)) :=
      ev_frame hL.frame hget1 (by decide) (by rfl) (by rfl) (by rfl) hvs1
    -- lvalue: `&ptr->offset`
    have hd0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg0
      · rfl
      · rfl
      · rfl
    have hl0 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
        (.Efield (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14)
          100100273112 T2) b (Ptrofs.add ofs (Ptrofs.repr 12)) .Full := by
      apply lv_field
      · exact hd0
      · rfl
      · exact co_ok
      · exact field_offset_off
    have hderef : DerefLoc (globalenvC p) T2 m₂ b
        (Ptrofs.add ofs (Ptrofs.repr 12)) .Full E0 (Val.Vint (Wrd.repr 32 1)) := by
      apply DerefLoc.deref_loc_value
      · rfl
      · rfl
      · simpa [Mem.loadv] using hoff₂
    have hop := add_long b ofs m₂
    have hcast := cast_long_int m₂
    have hex := LibMem.store_exists_of_validAccess hva (Val.Vint (Wrd.repr 32 5))
    obtain ⟨m', hst⟩ := hex
    have hstorev : Mem.storev .Mint32 m₂ (Val.Vptr b (Ptrofs.add ofs (Ptrofs.repr 12)))
        (Val.Vint (Wrd.repr 32 5)) = some m' := by
      simpa [Mem.storev] using hst
    have hasg : AssignLoc (globalenvC p) T2 m₂ b (Ptrofs.add ofs (Ptrofs.repr 12))
        .Full (Val.Vint (Wrd.repr 32 5)) E0 m' (Val.Vint (Wrd.repr 32 5)) := by
      apply AssignLoc.assign_loc_value
      · rfl
      · rfl
      · exact hstorev
    csp_steps
    have hfind : Exec.findRedex .RV
        (Expr.Eassignop BinaryOperation.Oadd
          (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
            100100273112 T2)
          (Expr.Evalof (Expr.Evar 324568 T3) T3) T3 T2) =
        some ((fun x => x), Expr.Eassignop BinaryOperation.Oadd
          (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
            100100273112 T2)
          (Expr.Evalof (Expr.Evar 324568 T3) T3) T3 T2) := rfl
    apply wp_assignop_at (Q := advSpec.Post x [Val.Vptr b ofs, Val.Vlong (Wrd.repr 64 4)] m)
      (n := n) (t := E0) (k := .Kdo (.Kstop)) (e := e)
      (f := fn_bpf_dynptr_advance_offset_bits) (tyres := T3) (ty := T2)
      (C := fun x => x)
      (v1 := Val.Vint (Wrd.repr 32 1)) (v2 := Val.Vlong (Wrd.repr 64 4))
      (v3 := Val.Vlong (Wrd.repr 64 5)) (v4 := Val.Vint (Wrd.repr 32 5))
      (m' := m') (v' := Val.Vint (Wrd.repr 32 5))
    · exact hfind
    · exact hl0
    · exact hderef
    · exact harg1
    · exact hop
    · exact hcast
    · exact hasg
    · rfl
    · rfl
    · have hpos : 1 ≤ b := by
        have h := hwritable
        simp only [Mem.validAccess, Bool.and_eq_true] at h
        have hsize : 0 < MemoryChunk.Mint32.size := by decide
        exact hflat.1.block_pos_of_perm (Mem.rangePerm_first (by omega) h.1)
      have hlt : b < m.nextblock := of_decide_eq_true (by simpa [Mem.validBlock] using hbval)
      have hloc := loc_store_caller hL hst hpos hlt
      csp_steps
      apply wp_skip_ret_loc hloc
      intro mf h1 h2
      have hload : Mem.load .Mint32 m' b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 12))) =
          some (Val.Vint (Wrd.repr 32 5)) := by
        have h := Mem.load_store_same (chunk := .Mint32) (m := m₂) (m' := m')
          (b := b) (ofs := Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 12)))
          (v := Val.Vint (Wrd.repr 32 5)) hpos hst
        simpa [Val.loadResult] using h
      have hb' : Mem.validBlock m' b = true := by
        rw [Mem.validBlock_store hst]; exact Mem.validBlock_unchangedOn hu hbval
      refine ⟨rfl, rfl, b, ofs, ?_⟩
      exact Mem.load_unchangedOn h2 hb' (fun o _ _ => hbnd) hload

theorem adv_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_bpf_dynptr_advance_offset_bits)
      (advSpec.full (globalenvC p) (CFundef.Internal fn_bpf_dynptr_advance_offset_bits)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (adv_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem adv_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "bpf_dynptr_advance_offset_bits" advSpec.Pre advSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (adv_specOK S hS)

theorem adv_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "bpf_dynptr_advance_offset_bits" advSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (adv_specOK S hS)

end Klean.DynptrAdv
