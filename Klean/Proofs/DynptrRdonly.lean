import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Testing.DynptrRdonlySrc
import Klean.Testing.DynptrRdonlyProg

/-!
WP proof for the unmodified kernel helper extract `c/kernel/dynptr_rdonly.c`
(`__bpf_dynptr_is_rdonly` from `kernel/bpf/helpers.c`).

Spec (concrete input `struct bpf_dynptr_kern` with `size = 1 << 31`, the read-only
bit): the function returns `true` (1). The `data`/`offset` fields do not affect
the result.
-/
namespace Klean.DynptrRdonly

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.DynptrRdonlySrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.DynptrRdonly.p

theorem wf : VerifierWF.Wf Klean.Testing.DynptrRdonlySrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.DynptrRdonly.p Klean.Testing.DynptrRdonlySrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.DynptrRdonly.p Klean.Testing.DynptrRdonlySrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "__bpf_dynptr_is_rdonly") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn___bpf_dynptr_is_rdonly) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "__bpf_dynptr_is_rdonly") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn___bpf_dynptr_is_rdonly := by
  intro b fd' hb hf
  rw [find_sym] at hb
  cases hb
  rw [find_fd] at hf
  cases hf
  rfl

/-- The composite environment holds the one struct definition of the extract. -/
theorem p_ce : p.progCompEnv = PTree.set 1691052651032045018074904139
    { coSu := StructOrUnion.Struct,
      coMembers := [Member.Member_plain 19518093 T1, Member.Member_plain 20591772 T2,
        Member.Member_plain 100100273112 T2],
      coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 } PTree.empty := by
  rfl

theorem co_ok : (globalenvC p).genvCenv.get 1691052651032045018074904139 = some
    { coSu := StructOrUnion.Struct,
      coMembers := [Member.Member_plain 19518093 T1, Member.Member_plain 20591772 T2,
        Member.Member_plain 100100273112 T2],
      coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 } := by
  show p.progCompEnv.get _ = _
  rw [p_ce]
  simp [PTree.get_set_same]

theorem field_size_off : fieldOffset (globalenvC p).genvCenv 20591772
    [Member.Member_plain 19518093 T1, Member.Member_plain 20591772 T2,
      Member.Member_plain 100100273112 T2] =
    .OK (8, Bitfield.Full) := by rfl

/-- The caller's memory is unchanged on its blocks at function entry. -/
theorem frame_mem (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (hL : Loc (globalenvC p) fn___bpf_dynptr_is_rdonly e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k p hP hv => h.perm b o k p ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩

/-- Parameter `ptr` evaluates to the caller's pointer. -/
theorem arg_ptr_eval (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (b : Block) (ofs : Ptrofs)
    (hL : Loc (globalenvC p) fn___bpf_dynptr_is_rdonly e m (fun _ _ => False) m₂ vs)
    (hvs : vs[0]? = some (some (Val.Vptr b ofs))) :
    Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (.Evalof (.Evar 374617 T15) T15) (Val.Vptr b ofs) := by
  have hj : idx fn___bpf_dynptr_is_rdonly 374617 < (decls fn___bpf_dynptr_is_rdonly).length := by decide
  have hx : (decls fn___bpf_dynptr_is_rdonly)[idx fn___bpf_dynptr_is_rdonly 374617].1 = 374617 := by rfl
  have ht : (decls fn___bpf_dynptr_is_rdonly)[idx fn___bpf_dynptr_is_rdonly 374617].2 = T15 := by rfl
  have hget : e.get 374617 = some (m.nextblock + 0, T15) := by
    have := hL.get hj hx ht
    have hidx : idx fn___bpf_dynptr_is_rdonly 374617 = 0 := by rfl
    simpa [hidx] using this
  exact ev_frame (e := e) (f := fn___bpf_dynptr_is_rdonly) (m := m₂) (nb := m.nextblock)
    (vs := vs) (x := 374617) (ty := T15) (j := 0) (chunk := MemoryChunk.Mptr)
    (v := Val.Vptr b ofs)
    hL.frame hget (by decide) (by rfl) (by rfl) (by rfl) (by simpa using hvs)

/-- The `ptr->size` field evaluates to its loaded 32-bit value. -/
theorem field_size_eval (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (b : Block) (ofs : Ptrofs) (v : Val)
    (hL : Loc (globalenvC p) fn___bpf_dynptr_is_rdonly e m (fun _ _ => False) m₂ vs)
    (hvs : vs[0]? = some (some (Val.Vptr b ofs)))
    (hv : Mem.load .Mint32 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) = some v) :
    Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 374617 T15) T15) T14) T14)
        20591772 T2) T2) v := by
  have h1 := arg_ptr_eval e m m₂ vs b ofs hL hvs
  have hd : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14) (Val.Vptr b ofs) := by
    apply ev_copy
    · apply lv_deref; exact h1
    · rfl
    · rfl
    · rfl
  have hl1 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
      (.Efield (.Evalof (.Ederef (.Evalof (.Evar 374617 T15) T15) T14) T14)
        20591772 T2) b
      (Ptrofs.add ofs (Ptrofs.repr 8)) .Full := by
    apply lv_field
    · exact hd
    · rfl
    · exact co_ok
    · exact field_size_off
  exact ev_load hl1 rfl rfl rfl (by simpa [Mem.loadv] using hv)

/-- Spec: a struct with `size = 0x80000000` (read-only bit set) yields `1`. -/
def rdonlySpec : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs] ∧
      b < m.nextblock ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint (Wrd.repr 32 2147483648))
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.ofBool true

theorem rdonly_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, rdonlySpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn___bpf_dynptr_is_rdonly) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (rdonlySpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn___bpf_dynptr_is_rdonly) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hsize⟩
  subst hargs
  apply wp_entry_loc (f := fn___bpf_dynptr_is_rdonly)
  · show entryCheck (globalenvC p).genvCenv fn___bpf_dynptr_is_rdonly = true; decide
  · show frameCheck (globalenvC p).genvCenv fn___bpf_dynptr_is_rdonly = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn___bpf_dynptr_is_rdonly
    have hu := frame_mem e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hs₂ : Mem.load .Mint32 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint (Wrd.repr 32 2147483648)) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hsize
    have hvs0 : (entryVals fn___bpf_dynptr_is_rdonly [Val.Vptr b ofs])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have hsE := field_size_eval e m m₂ _ b ofs (Val.Vint (Wrd.repr 32 2147483648))
      hL hvs0 hs₂
    csp_steps
    csp_simple
    csp_ret
    intro m' h1 h2
    exact ⟨rfl, rfl⟩

theorem rdonly_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn___bpf_dynptr_is_rdonly)
      (rdonlySpec.full (globalenvC p) (CFundef.Internal fn___bpf_dynptr_is_rdonly)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (rdonly_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem rdonly_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "__bpf_dynptr_is_rdonly" rdonlySpec.Pre rdonlySpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (rdonly_specOK S hS)

theorem rdonly_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "__bpf_dynptr_is_rdonly" rdonlySpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (rdonly_specOK S hS)

end Klean.DynptrRdonly
