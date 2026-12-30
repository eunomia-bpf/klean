import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import Klean.Proofs.RingbufSpace

/-!
Generalised kernel `bpf_ringbuf_has_space` proof: arbitrary `mask`,
`overwrite_mode`, `new_prod_pos`, `cons_pos`, `pend_pos` (unsigned 64-bit),
under the precondition that the two span tests pass (the non-overwrite test
being required only when `overwrite_mode == 0`). Result is 1 (true).
-/
namespace Klean.RingbufSpaceGen

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.RingbufSpaceSrc
open Klean.RingbufSpace (p frame_mem co_ok field_mask_off field_over_off field_mask_eval field_over_eval)

set_option maxRecDepth 200000



theorem ev_long (e : CEnv) (m m₂ : Mem) (vs : List (Option Val)) (id : Ident) (j : Nat) (val : I64)
    (hL : Loc (globalenvC p) fn_bpf_ringbuf_has_space e m (fun _ _ => False) m₂ vs)
    (hget : e.get id = some (m.nextblock + j, T0)) (hj : j < (decls fn_bpf_ringbuf_has_space).length)
    (hty : (decls fn_bpf_ringbuf_has_space)[j].2 = T0)
    (hvs : vs[j]? = some (some (Val.Vlong val))) :
    Cstrategy.EvalSimpleRvalue (globalenvC p) e m₂ (.Evalof (.Evar id T0) T0) (Val.Vlong val) :=
  ev_frame hL.frame hget hj hty (by rfl) (by rfl) hvs

def spaceSpecG (np cp pp : I64) : Spec.{0} where
  X := Int
  Pre := fun m args _ =>
    ∃ (b : Block) (ofs : Ptrofs) (maskv : I64) (owv : I32),
      args = [Val.Vptr b ofs, Val.Vlong np, Val.Vlong cp, Val.Vlong pp] ∧
      b < m.nextblock ∧
      Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some (Val.Vlong maskv) ∧
      Mem.load .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) = some (Val.Vint owv) ∧
      (Wrd.cmpu Comparison.Cgt (Wrd.sub np pp) maskv = false) ∧
      (if owv == 0 then Wrd.cmpu Comparison.Cgt (Wrd.sub np cp) maskv = false else true)
  Post := fun _ _ _ t v _ => t = E0 ∧ v = Val.Vint (Wrd.repr 32 1)

theorem spaceG_body (np cp pp : I64) (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, (spaceSpecG np cp pp).Pre m args x → Flat (globalenvC p)
      (CFundef.Internal fn_bpf_ringbuf_has_space) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS,
                 hge := hge, E := fun _ => True, E_mono := fun _ hn => hn })
        ((spaceSpecG np cp pp).Post x args m) n E0
        (.Callstate (CFundef.Internal fn_bpf_ringbuf_has_space) args .Kstop m) := by
  intro m args x hpre hflat n
  rcases hpre with ⟨b, ofs, maskv, owv, hargs, hbnd, hmask, hover, h1, h2⟩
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
    have hm₂ : Mem.load .Mint64 m₂ b (Ptrofs.unsigned ofs) = some (Val.Vlong maskv) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hmask
    have ho₂ : Mem.load .Mint32 m₂ b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
        some (Val.Vint owv) :=
      Mem.load_unchangedOn hu hbval (fun o _ _ => by omega) hover
    have hvs : (entryVals fn_bpf_ringbuf_has_space
        [Val.Vptr b ofs, Val.Vlong np, Val.Vlong cp, Val.Vlong pp]) =
        (entryVals fn_bpf_ringbuf_has_space
        [Val.Vptr b ofs, Val.Vlong np, Val.Vlong cp, Val.Vlong pp]) := rfl
    have hvs0 : (entryVals fn_bpf_ringbuf_has_space
        [Val.Vptr b ofs, Val.Vlong np, Val.Vlong cp, Val.Vlong pp])[0]? =
        some (some (Val.Vptr b ofs)) := by rfl
    have hco := co_ok
    have hoffm := field_mask_off
    have hoffo := field_over_off
    have hmaskE := field_mask_eval e m m₂ _ b ofs (Val.Vlong maskv) hL hvs0 hm₂
    -- evaluate parameters
    have hget1 : e.get 6816539805500271362967 = some (m.nextblock + 1, T0) := by
      have hj : idx fn_bpf_ringbuf_has_space 6816539805500271362967 < (decls fn_bpf_ringbuf_has_space).length := by decide
      have hx : (decls fn_bpf_ringbuf_has_space)[idx fn_bpf_ringbuf_has_space 6816539805500271362967].1 = 6816539805500271362967 := by rfl
      have ht : (decls fn_bpf_ringbuf_has_space)[idx fn_bpf_ringbuf_has_space 6816539805500271362967].2 = T0 := by rfl
      have := hL.get hj hx ht
      have hidx : idx fn_bpf_ringbuf_has_space 6816539805500271362967 = 1 := by rfl
      simpa [hidx] using this
    have hget2 : e.get 406297437632012 = some (m.nextblock + 2, T0) := by
      have hj : idx fn_bpf_ringbuf_has_space 406297437632012 < (decls fn_bpf_ringbuf_has_space).length := by decide
      have hx : (decls fn_bpf_ringbuf_has_space)[idx fn_bpf_ringbuf_has_space 406297437632012].1 = 406297437632012 := by rfl
      have ht : (decls fn_bpf_ringbuf_has_space)[idx fn_bpf_ringbuf_has_space 406297437632012].2 = T0 := by rfl
      have := hL.get hj hx ht
      have hidx : idx fn_bpf_ringbuf_has_space 406297437632012 = 2 := by rfl
      simpa [hidx] using this
    have hget3 : e.get 406297433699225 = some (m.nextblock + 3, T0) := by
      have hj : idx fn_bpf_ringbuf_has_space 406297433699225 < (decls fn_bpf_ringbuf_has_space).length := by decide
      have hx : (decls fn_bpf_ringbuf_has_space)[idx fn_bpf_ringbuf_has_space 406297433699225].1 = 406297433699225 := by rfl
      have ht : (decls fn_bpf_ringbuf_has_space)[idx fn_bpf_ringbuf_has_space 406297433699225].2 = T0 := by rfl
      have := hL.get hj hx ht
      have hidx : idx fn_bpf_ringbuf_has_space 406297433699225 = 3 := by rfl
      simpa [hidx] using this
    have hvs1 : (entryVals fn_bpf_ringbuf_has_space
        [Val.Vptr b ofs, Val.Vlong np, Val.Vlong cp, Val.Vlong pp])[1]? =
        some (some (Val.Vlong np)) := by rfl
    have hvs2 : (entryVals fn_bpf_ringbuf_has_space
        [Val.Vptr b ofs, Val.Vlong np, Val.Vlong cp, Val.Vlong pp])[2]? =
        some (some (Val.Vlong cp)) := by rfl
    have hvs3 : (entryVals fn_bpf_ringbuf_has_space
        [Val.Vptr b ofs, Val.Vlong np, Val.Vlong cp, Val.Vlong pp])[3]? =
        some (some (Val.Vlong pp)) := by rfl
    have hE1 := ev_long e m m₂ _ 6816539805500271362967 1 np hL hget1 (by decide) (by rfl) hvs1
    have hE2 := ev_long e m m₂ _ 406297437632012 2 cp hL hget2 (by decide) (by rfl) hvs2
    have hE3 := ev_long e m m₂ _ 406297433699225 3 pp hL hget3 (by decide) (by rfl) hvs3
    csp_steps
    csp_simple
    apply wp_val_if (boolVal_ofBool _ _ _ _)
    · intro hlt
      have h1' : Wrd.ltu maskv (Wrd.sub np pp) = false := h1
      rw [h1'] at hlt; cases hlt
    · intro hnf
      csp_steps
      csp_simple
      have hoverE := field_over_eval e m m₂ _ b ofs (Val.Vint owv) hL hvs0 ho₂
      have hbv : boolVal (Val.Vint owv) T1 m₂ = some (decide (!(owv == 0))) := by
        show (some (!(owv == 0)) : Option Bool) = _
        rfl
      apply wp_val_if hbv
      · intro hb
        -- overwrite_mode != 0: returns 1
        csp_steps
        apply wp_ret_loc hL (v := Val.Vint (Wrd.repr 32 1)) (by rfl) (by rfl)
        intro m' h1' h2'
        exact ⟨rfl, rfl⟩
      · intro hb
        -- overwrite_mode == 0: second condition is false by h2
        have hb0 : owv = 0 := by
          have := hb
          simp at this
          exact this
        have h2' : Wrd.cmpu Comparison.Cgt (Wrd.sub np cp) maskv = false := by
          have h := h2
          simp [hb0] at h
          exact h
        csp_steps
        csp_simple
        apply wp_val_if (boolVal_ofBool _ _ _ _)
        · intro hlt
          have : Wrd.ltu maskv (Wrd.sub np cp) = false := h2'
          rw [this] at hlt; cases hlt
        · intro hnf
          csp_steps
          apply wp_ret_loc hL (v := Val.Vint (Wrd.repr 32 1)) (by rfl) (by rfl)
          intro m' h1' h2'
          exact ⟨rfl, rfl⟩

end Klean.RingbufSpaceGen
