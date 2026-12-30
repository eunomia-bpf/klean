import SafeCompCert.CsemDirect.WP.Tactics
import CompCert.Lib.MapsProof
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Testing.DynptrSizeofSrc
import Klean.Testing.DynptrSizeofProg

/-!
WP proofs for the kernel dynptr helper extracts `c/kernel/dynptr_sizeof.c`
(`bpf_dynptr_get_type`, `__bpf_dynptr_size` from `kernel/bpf/helpers.c`).

Concrete statements: a local dynptr (`type = 1`, `size = 0x10000010`) is not
`BPF_DYNPTR_TYPE_FILE`, and `__bpf_dynptr_size` returns its 24-bit size `16`.
-/
namespace Klean.DynptrSizeof

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.DynptrSizeofSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.DynptrSizeof.p

theorem wf : VerifierWF.Wf Klean.Testing.DynptrSizeofSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

/-- The two composite structs of the extract. -/
def c1 : Composite :=
  { coSu := StructOrUnion.Struct,
    coMembers := [Member.Member_plain 19518093 T1, Member.Member_plain 20591772 T2,
      Member.Member_plain 100100273112 T2],
    coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 }
def c2 : Composite :=
  { coSu := StructOrUnion.Struct,
    coMembers := [Member.Member_plain 100100273112 T3, Member.Member_plain 20591772 T3],
    coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 }
def ceVal : CompositeEnv :=
  PTree.set 1773606952132562264032719292513973835 c2
    (PTree.set 1691052651032045018074904139 c1 PTree.empty)
def pVal : CsyntaxProgram :=
  { progDefs := defs, progPublic := pub, progMain := mainId, progTypes := types, progCompEnv := ceVal }

theorem comp1 : compositeOfDef PTree.empty 1691052651032045018074904139 StructOrUnion.Struct
    [Member.Member_plain 19518093 T1, Member.Member_plain 20591772 T2,
      Member.Member_plain 100100273112 T2] noattr = .OK c1 := by
  unfold compositeOfDef; simp only; rfl

theorem comp2 : compositeOfDef (PTree.set 1691052651032045018074904139 c1 PTree.empty)
    1773606952132562264032719292513973835 StructOrUnion.Struct
    [Member.Member_plain 100100273112 T3, Member.Member_plain 20591772 T3] noattr = .OK c2 := by
  unfold compositeOfDef
  simp only [PTree.get_set_ne (by decide : (1773606952132562264032719292513973835 : Positive) ≠
    1691052651032045018074904139)]
  rfl

theorem ce_eq : buildCompositeEnv types = .OK ceVal := by
  unfold buildCompositeEnv addCompositeDefinitions types
  dsimp only
  simp only [comp1]
  dsimp only [addCompositeDefinitions]
  simp only [comp2]
  rfl

theorem mp_eq : makeProgram types defs pub mainId = .OK pVal := by
  unfold makeProgram
  simp only [ce_eq]
  rfl

theorem getOK_ok {A : Type} {a : A} {r : Res A} (h : r = .OK a)
    (hk : SafeCompCert.Testing.FinalNonVacuity.isOK r = true) :
    SafeCompCert.Testing.FinalNonVacuity.getOK r hk = a := by
  subst h
  rfl

theorem p_eq : p = pVal := by
  show Klean.Testing.DynptrSizeof.p = pVal
  unfold Klean.Testing.DynptrSizeof.p
  exact getOK_ok mp_eq _

theorem p_defs : p.progDefs = defs := by
  have hp : Klean.Testing.DynptrSizeof.p = pVal := p_eq
  change Klean.Testing.DynptrSizeof.p.progDefs = defs
  rw [hp]
  rfl
theorem p_pub : p.progPublic = pub := by
  have hp : Klean.Testing.DynptrSizeof.p = pVal := p_eq
  change Klean.Testing.DynptrSizeof.p.progPublic = pub
  rw [hp]
  rfl
theorem p_ce : p.progCompEnv = ceVal := by
  have hp : Klean.Testing.DynptrSizeof.p = pVal := p_eq
  change Klean.Testing.DynptrSizeof.p.progCompEnv = ceVal
  rw [hp]
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "__bpf_dynptr_size") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn___bpf_dynptr_size) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "__bpf_dynptr_size") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn___bpf_dynptr_size := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

/-- Caller memory unchanged on caller blocks at function entry. -/
theorem frame_mem {f : Function} (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (hL : Loc (globalenvC p) f e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k pr hP hv => h.perm b o k pr ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩

theorem co_type_ok : (globalenvC p).genvCenv.get 1691052651032045018074904139 = some c1 := by
  show p.progCompEnv.get _ = _
  rw [p_ce]
  show PTree.get 1691052651032045018074904139 ceVal = some c1
  simp only [ceVal]
  rw [PTree.get_set_ne (by decide : (1691052651032045018074904139 : Positive) ≠ 1773606952132562264032719292513973835)]
  rw [PTree.get_set_same (by decide : 1 ≤ (1691052651032045018074904139 : Positive))]

theorem field_size_off : fieldOffset (globalenvC p).genvCenv 20591772
    [Member.Member_plain 19518093 T1, Member.Member_plain 20591772 T2,
      Member.Member_plain 100100273112 T2] =
    .OK (8, Bitfield.Full) := by rfl

theorem field_size_eval {f : Function} {pn : Ident} (e : CEnv) (m : Mem) (m₂ : Mem)
    (vs : List (Option Val)) (b : Block) (ofs : Ptrofs) (v : Val)
    (hj0 : 0 < (decls f).length) (ht0 : (decls f)[0].2 = T15)
    (hget : e.get pn = some (m.nextblock + 0, T15))
    (hL : Loc (globalenvC p) f e m (fun _ _ => False) m₂ vs)
    (hvs : vs[0]? = some (some (Val.Vptr b ofs)))
    (hv : Mem.load .Mint32 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) = some v) :
    Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar pn T15) T15) T14) T14)
        20591772 T2) T2) v := by
  have h1 := ev_frame (e := e) (f := f) (m := m₂) (nb := m.nextblock)
    (vs := vs) (x := pn) (ty := T15) (j := 0) (chunk := MemoryChunk.Mptr)
    (v := Val.Vptr b ofs) hL.frame hget hj0 ht0 (by rfl) (by rfl) (by simpa using hvs)
  have hd : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (.Evalof (.Ederef (.Evalof (.Evar pn T15) T15) T14) T14) (Val.Vptr b ofs) := by
    apply ev_copy
    · apply lv_deref; exact h1
    · rfl
    · rfl
    · rfl
  have hl1 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
      (.Efield (.Evalof (.Ederef (.Evalof (.Evar pn T15) T15) T14) T14)
        20591772 T2) b
      (Ptrofs.add ofs (Ptrofs.repr 8)) .Full := by
    apply lv_field
    · exact hd
    · rfl
    · exact co_type_ok
    · exact field_size_off
  exact ev_load hl1 rfl rfl rfl (by simpa [Mem.loadv] using hv)

/-- Spec for `__bpf_dynptr_size(ptr)`: with `size = 0x10000010` (type `LOCAL`,
size 16) it returns the 64-bit size `16`. -/
def sizeSpec : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs] ∧
      b < m.nextblock ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint (Wrd.repr 32 268435472))
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vlong (Wrd.repr 64 16)

theorem size_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, sizeSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn___bpf_dynptr_size) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (sizeSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn___bpf_dynptr_size) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hsize⟩
  subst hargs
  apply wp_entry_loc (f := fn___bpf_dynptr_size)
  · show entryCheck (globalenvC p).genvCenv fn___bpf_dynptr_size = true; decide
  · show frameCheck (globalenvC p).genvCenv fn___bpf_dynptr_size = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn___bpf_dynptr_size
    have hu := frame_mem (f := fn___bpf_dynptr_size) e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hs₂ : Mem.load .Mint32 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint (Wrd.repr 32 268435472)) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hsize
    have hj : idx fn___bpf_dynptr_size 374617 < (decls fn___bpf_dynptr_size).length := by decide
    have ht : (decls fn___bpf_dynptr_size)[idx fn___bpf_dynptr_size 374617].2 = T15 := by rfl
    have hget := hL.get hj (by rfl) ht
    have hidx : idx fn___bpf_dynptr_size 374617 = 0 := by rfl
    have hlv : e.get 374617 = some (m.nextblock + 0, T15) := by simpa [hidx] using hget
    have harg : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
        (.Evalof (.Evar 374617 T15) T15) (Val.Vptr b ofs) := by
      refine ev_frame (e := e) (f := fn___bpf_dynptr_size) (m := m₂) (nb := m.nextblock)
        (vs := entryVals fn___bpf_dynptr_size [Val.Vptr b ofs]) hL.frame ?_ hj ht
        (chunk := MemoryChunk.Mptr) (by rfl) (by rfl) ?_
      · exact hlv
      · rfl
    have hptrE := field_size_eval (f := fn___bpf_dynptr_size) (pn := 374617) e m m₂
      (entryVals fn___bpf_dynptr_size [Val.Vptr b ofs]) b ofs
      (Val.Vint (Wrd.repr 32 268435472)) (by decide) (by rfl) hlv hL (by rfl) hs₂
    csp_steps
    csp_simple
    apply wp_val_if (boolVal_ofBool _ _ _ _)
    · intro hb
      exfalso
      exact absurd hb (by decide)
    · intro hb
      csp_steps
      csp_simple
      csp_ret
      intro m' h1 h2
      exact ⟨rfl, rfl⟩

theorem size_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn___bpf_dynptr_size)
      (sizeSpec.full (globalenvC p) (CFundef.Internal fn___bpf_dynptr_size)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (size_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem size_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "__bpf_dynptr_size" sizeSpec.Pre sizeSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (size_specOK S hS)

theorem size_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "__bpf_dynptr_size" sizeSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (size_specOK S hS)

end Klean.DynptrSizeof
