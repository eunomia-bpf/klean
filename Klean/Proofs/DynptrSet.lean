import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Testing.DynptrSetSrc
import Klean.Testing.DynptrSetProg

/-!
WP proofs for the kernel dynptr mutators `c/kernel/dynptr_set.c`
(`bpf_dynptr_set_rdonly`, `bpf_dynptr_set_type` from `kernel/bpf/helpers.c`).

Concrete statement for `bpf_dynptr_set_rdonly`: on a `struct bpf_dynptr_kern`
whose `size` is `3`, setting the read-only bit stores `0x80000003` into the
caller's memory.
-/
namespace Klean.DynptrSet

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.DynptrSetSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.DynptrSet.p

theorem wf : VerifierWF.Wf Klean.Testing.DynptrSetSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

def co1 : Composite :=
  { coSu := StructOrUnion.Struct,
    coMembers := [Member.Member_plain 19518093 T1, Member.Member_plain 20591772 T2,
      Member.Member_plain 100100273112 T2],
    coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 }

theorem p_ce : p.progCompEnv = PTree.set 1691052651032045018074904139 co1 PTree.empty := by
  unfold p Klean.Testing.DynptrSet.p Klean.Testing.DynptrSetSrc.types
  rfl

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.DynptrSet.p Klean.Testing.DynptrSetSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.DynptrSet.p Klean.Testing.DynptrSetSrc.types
  rfl

theorem find_rdonly_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_dynptr_set_rdonly") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_rdonly_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_bpf_dynptr_set_rdonly) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd_rdonly : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_dynptr_set_rdonly") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_bpf_dynptr_set_rdonly := by
  intro b fd' hb hf
  rw [find_rdonly_sym] at hb
  cases hb
  rw [find_rdonly_fd] at hf
  cases hf
  rfl

theorem co_ok : (globalenvC p).genvCenv.get 1691052651032045018074904139 = some co1 := by
  show p.progCompEnv.get _ = _
  rw [p_ce]
  simp only [PTree.get_set_same (by decide : 1 ≤ (1691052651032045018074904139 : Positive))]

theorem field_size_off : fieldOffset (globalenvC p).genvCenv 20591772
    [Member.Member_plain 19518093 T1, Member.Member_plain 20591772 T2,
      Member.Member_plain 100100273112 T2] =
    .OK (8, Bitfield.Full) := by rfl

theorem frame_mem {f : Function} (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (hL : Loc (globalenvC p) f e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k pr hP hv => h.perm b o k pr ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩

theorem arg_ptr_eval {f : Function} {pn : Ident} (e : CEnv) (m : Mem) (m₂ : Mem)
    (vs : List (Option Val)) (b : Block) (ofs : Ptrofs)
    (hj0 : 0 < (decls f).length) (ht0 : (decls f)[0].2 = T15)
    (hget : e.get pn = some (m.nextblock + 0, T15))
    (hL : Loc (globalenvC p) f e m (fun _ _ => False) m₂ vs)
    (hvs : vs[0]? = some (some (Val.Vptr b ofs))) :
    Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (.Evalof (.Evar pn T15) T15) (Val.Vptr b ofs) :=
  ev_frame (e := e) (f := f) (m := m₂) (nb := m.nextblock)
    (vs := vs) (x := pn) (ty := T15) (j := 0) (chunk := MemoryChunk.Mptr)
    (v := Val.Vptr b ofs) hL.frame hget hj0 ht0 (by rfl) (by rfl) (by simpa using hvs)

/-- Spec: on `ptr->size = 3`, `bpf_dynptr_set_rdonly(ptr)` stores
`0x80000003` at `ptr->size` and returns void. -/
def rdonlySetSpec : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs] ∧ b < m.nextblock ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint (Wrd.repr 32 3)) ∧
      Mem.validAccess m .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
        .Writable = true
  Post := fun _ _ _ t v m' => t = E0 ∧ v = Val.Vundef ∧
    ∃ b ofs, Mem.load .Mint32 m' b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
      some (Val.Vint (Wrd.repr 32 2147483651))

theorem rdonlySet_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, rdonlySetSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_bpf_dynptr_set_rdonly) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (rdonlySetSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_bpf_dynptr_set_rdonly) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hsize, hwritable⟩
  subst hargs
  apply wp_entry_loc (f := fn_bpf_dynptr_set_rdonly)
  · show entryCheck (globalenvC p).genvCenv fn_bpf_dynptr_set_rdonly = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_bpf_dynptr_set_rdonly = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_bpf_dynptr_set_rdonly
    csp_steps
    -- arguments and the `ptr->size` normalised load
    have hj0 : 0 < (decls fn_bpf_dynptr_set_rdonly).length := by decide
    have ht0 : (decls fn_bpf_dynptr_set_rdonly)[0].2 = T15 := by rfl
    have hj : idx fn_bpf_dynptr_set_rdonly 374617 < (decls fn_bpf_dynptr_set_rdonly).length := by decide
    have ht : (decls fn_bpf_dynptr_set_rdonly)[idx fn_bpf_dynptr_set_rdonly 374617].2 = T15 := by rfl
    have hget := hL.get hj (by rfl) ht
    have hidx : idx fn_bpf_dynptr_set_rdonly 374617 = 0 := by rfl
    have hlv : e.get 374617 = some (m.nextblock + 0, T15) := by simpa [hidx] using hget
    have hvs : (entryVals fn_bpf_dynptr_set_rdonly [Val.Vptr b ofs])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have harg0 := arg_ptr_eval e m m₂ _ b ofs hj0 ht0 hlv hL hvs
    have hu := frame_mem (f := fn_bpf_dynptr_set_rdonly) e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hs₂ : Mem.load .Mint32 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint (Wrd.repr 32 3)) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hsize
    have hva : Mem.validAccess m₂ .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
        .Writable = true := by
      have h := hwritable
      simp only [Mem.validAccess] at h ⊢
      rw [Bool.and_eq_true] at h ⊢
      refine ⟨?_, ?_⟩
      · -- permissions unchanged on caller blocks
        rw [LibMem.rangePerm_iff]
        intro o h1 h2
        have hp := hu.perm b o .Cur .Writable (by exact hbnd) hbval
        rw [← hp]
        exact (LibMem.rangePerm_iff m b .Cur .Writable _ _).1 h.1 o h1 h2
      · exact h.2
    have hptrE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14)
          20591772 T2) T2) (Val.Vint (Wrd.repr 32 3)) := by
      have hd0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
          (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14) (Val.Vptr b ofs) := by
        apply ev_copy
        · apply lv_deref; exact harg0
        · rfl
        · rfl
        · rfl
      have hl0 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14)
            20591772 T2) b (Ptrofs.add ofs (Ptrofs.repr 8)) .Full := by
        apply lv_field
        · exact hd0
        · rfl
        · exact co_ok
        · exact field_size_off
      exact ev_load hl0 rfl rfl rfl (by simpa [Mem.loadv] using hs₂)
    -- assignment through the field pointer: `ptr->size = (ptr->size | 1 << 31)`
    have hd0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg0
      · rfl
      · rfl
      · rfl
    have hl0 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
        (.Efield (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14)
          20591772 T2) b (Ptrofs.add ofs (Ptrofs.repr 8)) .Full := by
      apply lv_field
      · exact hd0
      · rfl
      · exact co_ok
      · exact field_size_off
    have hsh : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oshl (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T2)
          (Expr.Eval (Val.Vint (Wrd.repr 32 31)) T7) T2) (Val.Vint (Wrd.repr 32 2147483648)) :=
      ev_binop (v1 := Val.Vint (Wrd.repr 32 1)) (v2 := Val.Vint (Wrd.repr 32 31))
        (v := Val.Vint (Wrd.repr 32 2147483648))
        (ev_val _ _) (ev_val _ _) (by rfl)
    have hor : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oor
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
            20591772 T2) T2)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T2)
            (Expr.Eval (Val.Vint (Wrd.repr 32 31)) T7) T2) T2)
        (Val.Vint (Wrd.repr 32 2147483651)) :=
      ev_binop (v1 := Val.Vint (Wrd.repr 32 3)) (v2 := Val.Vint (Wrd.repr 32 2147483648))
        (v := Val.Vint (Wrd.repr 32 2147483651))
        hptrE hsh (by rfl)
    have hshr := Cstrategy.Simple (Expr.Ebinop BinaryOperation.Oor
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
            20591772 T2) T2)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T2)
            (Expr.Eval (Val.Vint (Wrd.repr 32 31)) T7) T2) T2)
    -- go through `wp_assign` with the store obtained from `hva`
    have hex := LibMem.store_exists_of_validAccess hva (Val.Vint (Wrd.repr 32 2147483651))
    obtain ⟨m', hst⟩ := hex
    refine wp_assign_at (a := Expr.Eassign
        (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
          20591772 T2)
        (Expr.Ebinop BinaryOperation.Oor
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
            20591772 T2) T2)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T2)
            (Expr.Eval (Val.Vint (Wrd.repr 32 31)) T7) T2) T2) T2)
      (C := fun x => x) (l := Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
          20591772 T2) (ty := T2) (b := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 8))
      (bf := Bitfield.Full) (v := Val.Vint (Wrd.repr 32 2147483651))
      (v1 := Val.Vint (Wrd.repr 32 2147483651)) (m' := m')
      (v' := Val.Vint (Wrd.repr 32 2147483651))
      (r := Expr.Ebinop BinaryOperation.Oor
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
            20591772 T2) T2)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T2)
            (Expr.Eval (Val.Vint (Wrd.repr 32 31)) T7) T2) T2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rfl
    · exact hl0
    · exact hor
    · rfl
    · exact AssignLoc.assign_loc_value (Val.Vint (Wrd.repr 32 2147483651)) MemoryChunk.Mint32 m' (by rfl) (by rfl) hst
    · rfl
    · rfl
    · -- `Loc` after the caller store: footprint grows, so the frame regains
      -- `Sskip` at `Kstop` on memory `m'`.
      have hpos : 1 ≤ b := by
        have h := hwritable
        simp only [Mem.validAccess, Bool.and_eq_true] at h
        have hsize : 0 < MemoryChunk.Mint32.size := by decide
        exact hflat.1.block_pos_of_perm (Mem.rangePerm_first (by omega) h.1)
      have hlt : b < m.nextblock := of_decide_eq_true (by simpa [Mem.validBlock] using hbval)
      have hloc := loc_store_caller hL hst hpos hlt
      csp_steps
      apply wp_skip_ret_loc hloc
      intro mf h1 h2
      -- the stored word survives in `mf`: frame free left `m'` on caller
      -- blocks unchanged, and `store` wrote `0x80000003` at `ptr->size`
      have hload : Mem.load .Mint32 m' b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
          some (Val.Vint (Wrd.repr 32 2147483651)) := by
        have h := Mem.load_store_same (chunk := .Mint32) (m := m₂) (m' := m')
          (b := b) (ofs := Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
          (v := Val.Vint (Wrd.repr 32 2147483651)) hpos hst
        simpa [Val.loadResult] using h
      have hb' : Mem.validBlock m' b = true := by
        rw [Mem.validBlock_store hst]; exact Mem.validBlock_unchangedOn hu hbval
      refine ⟨rfl, rfl, b, ofs, ?_⟩
      exact Mem.load_unchangedOn h2 hb'
        (fun o _ _ => by
          exact hbnd) hload

theorem find_type_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_dynptr_set_type") = some 58 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_type_fd : Genv.findFunctPtr (globalenvC p).genvGenv 58 =
    some (CFundef.Internal fn_bpf_dynptr_set_type) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd_type : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "bpf_dynptr_set_type") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_bpf_dynptr_set_type := by
  intro b fd' hb hf
  rw [find_type_sym] at hb
  cases hb
  rw [find_type_fd] at hf
  cases hf
  rfl

/-- Spec: on `ptr->size = 3` and `type = 1`, `bpf_dynptr_set_type` stores
`0x10000003` at `ptr->size` and returns void. -/
def typeSetSpec : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 1)] ∧ b < m.nextblock ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint (Wrd.repr 32 3)) ∧
      Mem.validAccess m .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
        .Writable = true
  Post := fun _ _ _ t v m' => t = E0 ∧ v = Val.Vundef ∧
    ∃ b ofs, Mem.load .Mint32 m' b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
      some (Val.Vint (Wrd.repr 32 268435459))

theorem typeSet_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, typeSetSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_bpf_dynptr_set_type) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (typeSetSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_bpf_dynptr_set_type) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hsize, hwritable⟩
  subst hargs
  apply wp_entry_loc (f := fn_bpf_dynptr_set_type)
  · show entryCheck (globalenvC p).genvCenv fn_bpf_dynptr_set_type = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_bpf_dynptr_set_type = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_bpf_dynptr_set_type
    csp_steps
    have hj0 : 0 < (decls fn_bpf_dynptr_set_type).length := by decide
    have ht0 : (decls fn_bpf_dynptr_set_type)[0].2 = T15 := by rfl
    have hget := hL.get (show idx fn_bpf_dynptr_set_type 374617 <
        (decls fn_bpf_dynptr_set_type).length from by decide)
      (by rfl) (show (decls fn_bpf_dynptr_set_type)[idx fn_bpf_dynptr_set_type 374617].2 = T15 from by rfl)
    have hidx : idx fn_bpf_dynptr_set_type 374617 = 0 := by rfl
    have hlv : e.get 374617 = some (m.nextblock + 0, T15) := by simpa [hidx] using hget
    have hvs : (entryVals fn_bpf_dynptr_set_type
        [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 1)])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have harg0 := arg_ptr_eval e m m₂ _ b ofs hj0 ht0 hlv hL hvs
    -- second parameter `type`
    have hget1 := hL.get (show idx fn_bpf_dynptr_set_type 20551837 <
        (decls fn_bpf_dynptr_set_type).length from by decide)
      (by rfl) (show (decls fn_bpf_dynptr_set_type)[idx fn_bpf_dynptr_set_type 20551837].2 = T2 from by rfl)
    have hidx1 : idx fn_bpf_dynptr_set_type 20551837 = 1 := by rfl
    have hlv1 : e.get 20551837 = some (m.nextblock + 1, T2) := by simpa [hidx1] using hget1
    have hvst : (entryVals fn_bpf_dynptr_set_type
        [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 1)])[1]? =
        some (some (Val.Vint (Wrd.repr 32 1))) := by rfl
    have harg1 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 20551837 T2) T2) (Val.Vint (Wrd.repr 32 1)) :=
      ev_frame (e := e) (f := fn_bpf_dynptr_set_type) (m := m₂) (nb := m.nextblock)
        (vs := entryVals fn_bpf_dynptr_set_type [Val.Vptr b ofs, Val.Vint (Wrd.repr 32 1)])
        hL.frame hlv1 (by decide) (show (decls fn_bpf_dynptr_set_type)[1].2 = T2 from by rfl)
        (chunk := MemoryChunk.Mint32) (by rfl) (by rfl) hvst
    have hu := frame_mem (f := fn_bpf_dynptr_set_type) e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hs₂ : Mem.load .Mint32 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint (Wrd.repr 32 3)) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hsize
    have hva : Mem.validAccess m₂ .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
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
    have hptrE : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14)
          20591772 T2) T2) (Val.Vint (Wrd.repr 32 3)) := by
      have hd0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
          (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14) (Val.Vptr b ofs) := by
        apply ev_copy
        · apply lv_deref; exact harg0
        · rfl
        · rfl
        · rfl
      have hl0 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
          (.Efield (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14)
            20591772 T2) b (Ptrofs.add ofs (Ptrofs.repr 8)) .Full := by
        apply lv_field
        · exact hd0
        · rfl
        · exact co_ok
        · exact field_size_off
      exact ev_load hl0 rfl rfl rfl (by simpa [Mem.loadv] using hs₂)
    have hsh : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oshl (Expr.Evalof (Expr.Evar 20551837 T2) T2)
          (Expr.Eval (Val.Vint (Wrd.repr 32 28)) T7) T2) (Val.Vint (Wrd.repr 32 268435456)) :=
      ev_binop (v1 := Val.Vint (Wrd.repr 32 1)) (v2 := Val.Vint (Wrd.repr 32 28))
        (v := Val.Vint (Wrd.repr 32 268435456))
        harg1 (ev_val _ _) (by rfl)
    have hor : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (Expr.Ebinop BinaryOperation.Oor
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
            20591772 T2) T2)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Evalof (Expr.Evar 20551837 T2) T2)
            (Expr.Eval (Val.Vint (Wrd.repr 32 28)) T7) T2) T2)
        (Val.Vint (Wrd.repr 32 268435459)) :=
      ev_binop (v1 := Val.Vint (Wrd.repr 32 3)) (v2 := Val.Vint (Wrd.repr 32 268435456))
        (v := Val.Vint (Wrd.repr 32 268435459))
        hptrE hsh (by rfl)
    have hd0 : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14) (Val.Vptr b ofs) := by
      apply ev_copy
      · apply lv_deref; exact harg0
      · rfl
      · rfl
      · rfl
    have hl0 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
        (.Efield (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14)
          20591772 T2) b (Ptrofs.add ofs (Ptrofs.repr 8)) .Full := by
      apply lv_field
      · exact hd0
      · rfl
      · exact co_ok
      · exact field_size_off
    have hex := LibMem.store_exists_of_validAccess hva (Val.Vint (Wrd.repr 32 268435459))
    obtain ⟨m', hst⟩ := hex
    refine wp_assign_at (a := Expr.Eassign
        (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
          20591772 T2)
        (Expr.Ebinop BinaryOperation.Oor
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
            20591772 T2) T2)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Evalof (Expr.Evar 20551837 T2) T2)
            (Expr.Eval (Val.Vint (Wrd.repr 32 28)) T7) T2) T2) T2)
      (C := fun x => x) (l := Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
          20591772 T2) (ty := T2) (b := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 8))
      (bf := Bitfield.Full) (v := Val.Vint (Wrd.repr 32 268435459))
      (v1 := Val.Vint (Wrd.repr 32 268435459)) (m' := m')
      (v' := Val.Vint (Wrd.repr 32 268435459))
      (r := Expr.Ebinop BinaryOperation.Oor
          (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
            20591772 T2) T2)
          (Expr.Ebinop BinaryOperation.Oshl (Expr.Evalof (Expr.Evar 20551837 T2) T2)
            (Expr.Eval (Val.Vint (Wrd.repr 32 28)) T7) T2) T2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rfl
    · exact hl0
    · exact hor
    · rfl
    · exact AssignLoc.assign_loc_value (Val.Vint (Wrd.repr 32 268435459)) MemoryChunk.Mint32 m' (by rfl) (by rfl) hst
    · rfl
    · rfl
    · have hpos : 1 ≤ b := by
        have h := hwritable
        simp only [Mem.validAccess, Bool.and_eq_true] at h
        have hsize' : 0 < MemoryChunk.Mint32.size := by decide
        exact hflat.1.block_pos_of_perm (Mem.rangePerm_first (by omega) h.1)
      have hlt : b < m.nextblock := of_decide_eq_true (by simpa [Mem.validBlock] using hbval)
      have hloc := loc_store_caller hL hst hpos hlt
      csp_steps
      apply wp_skip_ret_loc hloc
      intro mf h1 h2
      have hload : Mem.load .Mint32 m' b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
          some (Val.Vint (Wrd.repr 32 268435459)) := by
        have h := Mem.load_store_same (chunk := .Mint32) (m := m₂) (m' := m')
          (b := b) (ofs := Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
          (v := Val.Vint (Wrd.repr 32 268435459)) hpos hst
        simpa [Val.loadResult] using h
      have hb' : Mem.validBlock m' b = true := by
        rw [Mem.validBlock_store hst]; exact Mem.validBlock_unchangedOn hu hbval
      refine ⟨rfl, rfl, b, ofs, ?_⟩
      exact Mem.load_unchangedOn h2 hb' (fun o _ _ => hbnd) hload

theorem rdonlySet_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_bpf_dynptr_set_rdonly)
      (rdonlySetSpec.full (globalenvC p) (CFundef.Internal fn_bpf_dynptr_set_rdonly)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (rdonlySet_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem rdonlySet_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "bpf_dynptr_set_rdonly" rdonlySetSpec.Pre rdonlySetSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd_rdonly (rdonlySet_specOK S hS)

theorem rdonlySet_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "bpf_dynptr_set_rdonly" rdonlySetSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd_rdonly (rdonlySet_specOK S hS)


theorem typeSet_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_bpf_dynptr_set_type)
      (typeSetSpec.full (globalenvC p) (CFundef.Internal fn_bpf_dynptr_set_type)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (typeSet_body S hS (LocalStore.genvOk_of_check check_p))

theorem typeSet_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "bpf_dynptr_set_type" typeSetSpec.Pre typeSetSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd_type (typeSet_specOK S hS)

theorem typeSet_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "bpf_dynptr_set_type" typeSetSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd_type (typeSet_specOK S hS)

end Klean.DynptrSet
