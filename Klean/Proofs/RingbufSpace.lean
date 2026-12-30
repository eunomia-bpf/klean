import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import Klean.Testing.RingbufSpaceProg
import Klean.Testing.RingbufSpaceSrc
import SafeCompCert.NameIdent
import SafeCompCert.CsemDirect.AnyClient.Wrappers

/-!
Data-plane proof preparation for the kernel extract `c/kernel/ringbuf_space.c`
(`bpf_ringbuf_has_space` from `kernel/bpf/ringbuf.c`).

The extracted function takes a pointer to `struct bpf_ringbuf` (with `mask` at
offset 0 and `overwrite_mode` at offset 8) and three `unsigned long` positions.
This module establishes the program's composite-environment facts and the
evaluation lemmas for the struct field loads; the full function-body judgement
builds on them.
-/
namespace Klean.RingbufSpace

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.RingbufSpaceSrc

set_option maxRecDepth 200000

abbrev p : CsyntaxProgram := Klean.Testing.RingbufSpace.p

/-- The composite environment holds the one struct definition of the extract. -/
theorem p_ce : p.progCompEnv = PTree.set 91624399013057984075
    { coSu := StructOrUnion.Struct,
      coMembers := [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1],
      coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 } PTree.empty := by
  rfl

theorem co_ok : (globalenvC p).genvCenv.get 91624399013057984075 = some
    { coSu := StructOrUnion.Struct,
      coMembers := [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1],
      coAttr := noattr, coSizeof := 16, coAlignof := 8, coRank := 0 } := by
  show p.progCompEnv.get _ = _
  rw [p_ce]
  simp [PTree.get_set_same]

theorem field_mask_off : fieldOffset (globalenvC p).genvCenv 22135446
    [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1] =
    .OK (0, Bitfield.Full) := by rfl

theorem field_over_off : fieldOffset (globalenvC p).genvCenv 23637241619428918858409944
    [Member.Member_plain 22135446 T0, Member.Member_plain 23637241619428918858409944 T1] =
    .OK (8, Bitfield.Full) := by rfl

/-- Adding byte offset 0 (`mask` at offset 0) leaves the pointer unchanged. -/
theorem ptrofs_add_zero (ofs : Ptrofs) : Ptrofs.add ofs (Ptrofs.repr 0) = ofs := by
  rw [show Ptrofs.repr 0 = 0#64 from rfl]
  simp [Ptrofs.add, Wrd.add]

/-- The caller's memory is unchanged on its blocks at function entry. -/
theorem frame_mem (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (hL : Loc (globalenvC p) fn_bpf_ringbuf_has_space e m (fun _ _ => False) m₂ vs) :
    Mem.UnchangedOn (fun b _ => b < m.nextblock) m m₂ := by
  have h := hL.fr
  exact ⟨h.nextblock, fun b o k p hP hv => h.perm b o k p ⟨hP, fun hf => hf⟩ hv,
    fun b o hP hv hp => h.contents b o ⟨hP, fun hf => hf⟩ hv hp⟩

/-- Parameter `rb` (the struct pointer) evaluates to the caller's pointer. -/
theorem arg_ptr_eval (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (b : Block) (ofs : Ptrofs)
    (hL : Loc (globalenvC p) fn_bpf_ringbuf_has_space e m (fun _ _ => False) m₂ vs)
    (hvs : vs[0]? = some (some (Val.Vptr b ofs))) :
    Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (.Evalof (.Evar 4827 T15) T15) (Val.Vptr b ofs) := by
  have hj : idx fn_bpf_ringbuf_has_space 4827 < (decls fn_bpf_ringbuf_has_space).length := by decide
  have hx : (decls fn_bpf_ringbuf_has_space)[idx fn_bpf_ringbuf_has_space 4827].1 = 4827 := by rfl
  have ht : (decls fn_bpf_ringbuf_has_space)[idx fn_bpf_ringbuf_has_space 4827].2 = T15 := by rfl
  have hget : e.get 4827 = some (m.nextblock + 0, T15) := by
    have := hL.get hj hx ht
    have hidx : idx fn_bpf_ringbuf_has_space 4827 = 0 := by rfl
    simpa [hidx] using this
  exact ev_frame (e := e) (f := fn_bpf_ringbuf_has_space) (m := m₂) (nb := m.nextblock)
    (vs := vs) (x := 4827) (ty := T15) (j := 0) (chunk := MemoryChunk.Mptr)
    (v := Val.Vptr b ofs)
    hL.frame hget (by decide) (by rfl) (by rfl) (by rfl) (by simpa using hvs)

/-- The `rb->mask` field evaluates to its loaded 64-bit value. -/
theorem field_mask_eval (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (b : Block) (ofs : Ptrofs) (v : Val)
    (hL : Loc (globalenvC p) fn_bpf_ringbuf_has_space e m (fun _ _ => False) m₂ vs)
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

/-! ## Field evaluation for `overwrite_mode` -/

theorem field_over_eval (e : CEnv) (m : Mem) (m₂ : Mem) (vs : List (Option Val))
    (b : Block) (ofs : Ptrofs) (v : Val)
    (hL : Loc (globalenvC p) fn_bpf_ringbuf_has_space e m (fun _ _ => False) m₂ vs)
    (hvs : vs[0]? = some (some (Val.Vptr b ofs)))
    (hv : Mem.load .Mint32 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) = some v) :
    Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (Expr.Evalof (Expr.Efield (Expr.Evalof (Expr.Ederef (Expr.Evalof (Expr.Evar 4827 T15) T15) T14) T14)
        23637241619428918858409944 T1) T1) v := by
  have h1 := arg_ptr_eval e m m₂ vs b ofs hL hvs
  have hd : Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂
      (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14) (Val.Vptr b ofs) := by
    apply ev_copy
    · apply lv_deref; exact h1
    · rfl
    · rfl
    · rfl
  have hl1 : Cstrategy.EvalSimpleLvalue (globalenvC p) e m₂
      (.Efield (.Evalof (.Ederef (.Evalof (.Evar 4827 T15) T15) T14) T14)
        23637241619428918858409944 T1) b
      (Ptrofs.add ofs (Ptrofs.repr 8)) .Full := by
    apply lv_field
    · exact hd
    · rfl
    · exact co_ok
    · exact field_over_off
  exact ev_load hl1 rfl rfl rfl (by simpa [Mem.loadv] using hv)

/-- Specification: `bpf_ringbuf_has_space(rb, 4, 0, 0)` with `mask = 15` and
`overwrite_mode = 0` returns `true` (1). -/
def spaceSpec : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ b ofs, args = [Val.Vptr b ofs, Val.Vlong 4, Val.Vlong 0, Val.Vlong 0] ∧
      b < m.nextblock ∧
      Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some (Val.Vlong 15) ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint 0)
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vint (Wrd.repr 32 1)

theorem has_space_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, spaceSpec.Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_bpf_ringbuf_has_space) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        (spaceSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_bpf_ringbuf_has_space) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, hargs, hbnd, hmask, hover⟩
  subst hargs
  apply wp_entry_loc (f := fn_bpf_ringbuf_has_space)
  · show entryCheck (globalenvC p).genvCenv fn_bpf_ringbuf_has_space = true; decide
  · show frameCheck (globalenvC p).genvCenv fn_bpf_ringbuf_has_space = true; decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_bpf_ringbuf_has_space
    have hu := frame_mem e m m₂ _ hL
    have hbval : Mem.validBlock m b = true := by simp [Mem.validBlock]; omega
    have hm₂ : Mem.load .Mint64 m₂ b (Ptrofs.unsigned ofs) = some (Val.Vlong 15) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hmask
    have ho₂ : Mem.load .Mint32 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint 0) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hover
    have hvs0 : (entryVals fn_bpf_ringbuf_has_space
        [Val.Vptr b ofs, Val.Vlong 4, Val.Vlong 0, Val.Vlong 0])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have hco := co_ok
    have hoffm := field_mask_off
    have hoffo := field_over_off
    have hmaskE := field_mask_eval e m m₂ _ b ofs (Val.Vlong 15) hL hvs0 hm₂
    csp_steps
    csp_simple
    apply wp_val_if (boolVal_ofBool _ _ _ _)
    · intro hlt
      have : (Wrd.ltu (15 : Wrd 64) (Wrd.sub 4 0) : Bool) = false := by decide
      rw [this] at hlt; cases hlt
    · intro hnf
      csp_steps
      csp_simple
      apply wp_val_if (v := Val.Vint 0) (ty := T1) (b := false) rfl
      · intro h; cases h
      · intro _
        csp_steps
        csp_simple
        apply wp_val_if (boolVal_ofBool _ _ _ _)
        · intro hlt
          have : (Wrd.ltu (15 : Wrd 64) (Wrd.sub 4 0) : Bool) = false := by decide
          rw [this] at hlt; cases hlt
        · intro hnf
          csp_steps
          csp_ret
          intro m' h1 h2
          exact ⟨rfl, rfl⟩


end Klean.RingbufSpace
