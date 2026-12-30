import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.LibMem.Perm
import Klean.Testing.RingbufTotalSrc
import Klean.Testing.RingbufTotalProg

/-!
WP proof for the unmodified kernel helper extract `c/kernel/ringbuf_total.c`
(`ringbuf_total_data_sz` from `kernel/bpf/ringbuf.c`: returns `rb->mask + 1`).

Spec (concrete input `struct bpf_ringbuf` with `mask = 15` and
`overwrite_mode = 0`): the function returns `16`.
-/
namespace Klean.RingbufTotal

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.RingbufTotalSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.RingbufTotal.p

theorem wf : VerifierWF.Wf Klean.Testing.RingbufTotalSrc.firstUnused p := by decide +kernel
theorem check_p : LocalStore.checkProgram p = true := by decide +kernel

theorem p_defs : p.progDefs = defs := by
  unfold p Klean.Testing.RingbufTotal.p Klean.Testing.RingbufTotalSrc.types
  rfl
theorem p_pub : p.progPublic = pub := by
  unfold p Klean.Testing.RingbufTotal.p Klean.Testing.RingbufTotalSrc.types
  rfl

theorem find_sym : Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ringbuf_total_data_sz") = some 57 := by
  unfold globalenvC CProgram.toProgram
  simp only [p_defs, p_pub, Genv.findSymbol, Genv.globalenv]
  decide +kernel

theorem find_fd : Genv.findFunctPtr (globalenvC p).genvGenv 57 =
    some (CFundef.Internal fn_ringbuf_total_data_sz) := by
  unfold globalenvC CProgram.toProgram Genv.findFunctPtr Genv.findDef
  simp only [p_defs, p_pub, Genv.globalenv]
  simp [Genv.addGlobals, Genv.addGlobal, Genv.emptyGenv, defs,
    PTree.get_set_same, PTree.get_set_ne]

theorem hfd : ∀ b fd', Genv.findSymbol (globalenvC p).genvGenv
    (NameIdent.ofString "ringbuf_total_data_sz") = some b →
    Genv.findFunctPtr (globalenvC p).genvGenv b = some fd' →
    fd' = CFundef.Internal fn_ringbuf_total_data_sz := by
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
  unfold p Klean.Testing.RingbufTotal.p Klean.Testing.RingbufTotalSrc.types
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
    (hL : Loc (globalenvC p) fn_ringbuf_total_data_sz e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k pr hP hv => h.perm b o k pr ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩

/-- Parameter `rb` evaluates to the caller's pointer. -/
theorem arg_ptr_eval (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (b : Block) (ofs : Ptrofs)
    (hL : Loc (globalenvC p) fn_ringbuf_total_data_sz e m (fun _ _ => False) m₂ vs)
    (hvs : vs[0]? = some (some (Val.Vptr b ofs))) :
    Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (.Evalof (.Evar 4827 T15) T15) (Val.Vptr b ofs) := by
  have hj : idx fn_ringbuf_total_data_sz 4827 < (decls fn_ringbuf_total_data_sz).length := by decide
  have hx : (decls fn_ringbuf_total_data_sz)[idx fn_ringbuf_total_data_sz 4827].1 = 4827 := by rfl
  have ht : (decls fn_ringbuf_total_data_sz)[idx fn_ringbuf_total_data_sz 4827].2 = T15 := by rfl
  have hget : e.get 4827 = some (m.nextblock + 0, T15) := by
    have := hL.get hj hx ht
    have hidx : idx fn_ringbuf_total_data_sz 4827 = 0 := by rfl
    simpa [hidx] using this
  exact ev_frame (e := e) (f := fn_ringbuf_total_data_sz) (m := m₂) (nb := m.nextblock)
    (vs := vs) (x := 4827) (ty := T15) (j := 0) (chunk := MemoryChunk.Mptr)
    (v := Val.Vptr b ofs)
    hL.frame hget (by decide) (by rfl) (by rfl) (by rfl) (by simpa using hvs)

/-- The `rb->mask` field evaluates to its loaded 64-bit value. -/
theorem field_mask_eval (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (b : Block) (ofs : Ptrofs) (v : Val)
    (hL : Loc (globalenvC p) fn_ringbuf_total_data_sz e m (fun _ _ => False) m₂ vs)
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

/-- Spec: `ringbuf_total_data_sz(rb)` with `mask = 15` returns `16`. -/
def totalSpec : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs] ∧ b < m.nextblock ∧
      Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some (Val.Vlong 15)
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vint (Wrd.repr 32 16)

theorem total_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, totalSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_ringbuf_total_data_sz) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (totalSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_ringbuf_total_data_sz) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hmask⟩
  subst hargs
  apply wp_entry_loc (f := fn_ringbuf_total_data_sz)
  · show entryCheck (globalenvC p).genvCenv fn_ringbuf_total_data_sz = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_ringbuf_total_data_sz = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_ringbuf_total_data_sz
    have hu := frame_mem e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hm₂ : Mem.load .Mint64 m₂ b (Ptrofs.unsigned ofs) = some (Val.Vlong 15) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hmask
    have hvs0 : (entryVals fn_ringbuf_total_data_sz [Val.Vptr b ofs])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have hmE := field_mask_eval e m m₂ _ b ofs (Val.Vlong 15) hL hvs0 hm₂
    csp_steps
    csp_simple
    csp_ret
    intro m' h1 h2
    exact ⟨rfl, rfl⟩

theorem total_specOK (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p (CFundef.Internal fn_ringbuf_total_data_sz)
      (totalSpec.full (globalenvC p) (CFundef.Internal fn_ringbuf_total_data_sz)) :=
  specOK_of_wp (c := { S := S, p := p, hS := hS,
                       hge := LocalStore.genvOk_of_check check_p,
                       E := fun _ => True, E_mono := fun _ hn => hn })
    (fun _ => trivial) (total_body S hS (LocalStore.genvOk_of_check check_p))

open SafeCompCert.CsemTCB SafeCompCert.CsemDirect

theorem total_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_spec_holds S p "ringbuf_total_data_sz" totalSpec.Pre totalSpec.Post :=
  AnyClient.fun_spec_holds_of_specOK wf check_p hS hfd (total_specOK S hS)

theorem total_safe (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    CSem_fun_safe S p "ringbuf_total_data_sz" totalSpec.Pre :=
  AnyClient.fun_safe_of_specOK wf check_p hS hfd (total_specOK S hS)

end Klean.RingbufTotal
