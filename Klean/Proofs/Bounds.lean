import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.LibcSpecMay
import Klean.Testing.BoundsSrc
import Klean.Testing.BoundsProg
import Klean.Testing.RingSrc
import Klean.Testing.RingProg
import SafeCompCert.CsemDirect.WP.Ints

/-!
Data-plane proof for the bounds helper module `bounds.c`:

* `clamp_nonneg(x)` returns `x` when `x ≥ 0`, else 0;
* `slot_ok(idx, len)` returns 1 exactly when `0 ≤ idx < len`.
-/
namespace Klean.Bounds

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.WP
open Klean.Testing.BoundsSrc

abbrev p : CsyntaxProgram := Klean.Testing.Bounds.p

/-- `clamp_nonneg` specification. -/
def clampSpec : Spec.{0} where
  X := Int
  Pre := fun _ args x => InInt x ∧ args = [Val.Vint (Wrd.repr 32 x)]
  Post := fun x _ _ t v _ =>
    t = E0 ∧ v = Val.Vint (Wrd.repr 32 (if x < 0 then 0 else x))

/-- `slot_ok` specification. -/
def slotSpec : Spec.{0} where
  X := Int × Int
  Pre := fun _ args x =>
    InInt x.1 ∧ InInt x.2 ∧
      args = [Val.Vint (Wrd.repr 32 x.1), Val.Vint (Wrd.repr 32 x.2)]
  Post := fun x _ _ t v _ =>
    t = E0 ∧ v = Val.Vint (Wrd.repr 32 (if 0 ≤ x.1 ∧ x.1 < x.2 then 1 else 0))

theorem inInt_zero : InInt (0 : Int) := by constructor <;> omega

theorem ltZero_of_reprLt0 {x : Int} (hx : InInt x)
    (h : (Wrd.repr 32 x).lt (Wrd.repr 32 0) = true) : x < 0 := by
  have h' := lt_repr32 (x := x) (y := 0) hx inInt_zero
  rw [h'] at h
  exact of_decide_eq_true h

theorem not_ltZero_of_reprLt0_false {x : Int} (hx : InInt x)
    (h : (Wrd.repr 32 x).lt (Wrd.repr 32 0) = false) : ¬ x < 0 := by
  intro hlt
  have h' := lt_repr32 (x := x) (y := 0) hx inInt_zero
  rw [h'] at h
  simp [hlt] at h

theorem clamp_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, clampSpec.Pre m args x →
      Flat (globalenvC p) (CFundef.Internal fn_clamp_nonneg) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS, hge := hge, E := fun _ => True,
                 E_mono := fun _ hn => hn })
        (clampSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_clamp_nonneg) args .Kstop m) := by
  intro m args x hargs hflat n
  dsimp [clampSpec] at hargs
  rcases hargs with ⟨hxint, hargs⟩
  dsimp [clampSpec] at x hxint
  subst hargs
  apply wp_entry_loc (f := fn_clamp_nonneg)
  · show entryCheck (globalenvC p).genvCenv fn_clamp_nonneg = true
    decide
  · show frameCheck (globalenvC p).genvCenv fn_clamp_nonneg = true
    decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_clamp_nonneg
    csp_steps
    csp_simple
    csp_steps
    · intro hlt
      have hxlt : x < 0 := ltZero_of_reprLt0 hxint hlt
      csp_steps
      csp_ret
      intro m' h1 h2
      dsimp [clampSpec]
      exact ⟨rfl, by simp [hxlt]⟩
    · intro hge'
      have hxge : ¬ x < 0 := not_ltZero_of_reprLt0_false hxint hge'
      csp_steps
      csp_ret
      intro m' h1 h2
      dsimp [clampSpec]
      exact ⟨rfl, by simp [hxge]⟩

theorem slot_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC p)) :
    ∀ m args x, slotSpec.Pre m args x →
      Flat (globalenvC p) (CFundef.Internal fn_slot_ok) m args → ∀ n,
      Wp (c := { S := S, p := p, hS := hS, hge := hge, E := fun _ => True,
                 E_mono := fun _ hn => hn })
        (slotSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal fn_slot_ok) args .Kstop m) := by
  intro m args x hargs hflat n
  dsimp [slotSpec] at hargs
  rcases hargs with ⟨hx1, hx2, hargs⟩
  dsimp [slotSpec] at x hx1 hx2
  subst hargs
  apply wp_entry_loc (f := fn_slot_ok)
  · show entryCheck (globalenvC p).genvCenv fn_slot_ok = true
    decide
  · show frameCheck (globalenvC p).genvCenv fn_slot_ok = true
    decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold fn_slot_ok
    csp_steps
    csp_set
    intro m1 hL1
    csp_steps
    csp_simple
    csp_steps
    · -- outer condition true: idx >= 0
      intro hge0b
      have hxge0 : 0 ≤ x.1 := by
        have h := ge_repr32 (x := x.1) (y := 0) hx1 inInt_zero
        rw [h] at hge0b
        exact of_decide_eq_true hge0b
      csp_steps
      csp_simple
      csp_steps
      · -- inner true: idx < len
        intro hltb
        have hxlt : x.1 < x.2 := by
          have h := lt_repr32 (x := x.1) (y := x.2) hx1 hx2
          rw [h] at hltb
          exact of_decide_eq_true hltb
        csp_steps
        csp_set
        intro m2 hL2
        csp_steps
        csp_ret
        intro m3 hu1 hu2
        dsimp [slotSpec]
        exact ⟨rfl, by simp [show 0 ≤ x.1 ∧ x.1 < x.2 by omega]⟩
      · -- inner false: idx >= len
        intro hflt
        have hxge1 : ¬ x.1 < x.2 := by
          intro hlt
          have h := lt_repr32 (x := x.1) (y := x.2) hx1 hx2
          rw [h] at hflt
          simp [hlt] at hflt
        csp_steps
        csp_ret
        intro m3 hu1 hu2
        dsimp [slotSpec]
        exact ⟨rfl, by simp [show ¬(0 ≤ x.1 ∧ x.1 < x.2) by omega]⟩
    · -- outer false: idx < 0
      intro hflt0
      have hxlt0 : ¬ 0 ≤ x.1 := by
        intro hge0
        have h := ge_repr32 (x := x.1) (y := 0) hx1 inInt_zero
        rw [h] at hflt0
        simp [hge0] at hflt0
      csp_steps
      csp_ret
      intro m3 hu1 hu2
      dsimp [slotSpec]
      exact ⟨rfl, by simp [show ¬(0 ≤ x.1 ∧ x.1 < x.2) by omega]⟩

/-- `mask_slot` specification: bitwise AND of two 32-bit masks. -/
def maskSpec : Spec.{0} where
  X := Int × Int
  Pre := fun _ args x =>
    InInt x.1 ∧ InInt x.2 ∧
      args = [Val.Vint (Wrd.repr 32 x.1), Val.Vint (Wrd.repr 32 x.2)]
  Post := fun x _ _ t v _ =>
    t = E0 ∧ v = Val.Vint (Wrd.and (Wrd.repr 32 x.1) (Wrd.repr 32 x.2))

theorem mask_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hge : LocalStore.GenvOk (globalenvC Klean.Testing.Ring.p)) :
    ∀ m args x, maskSpec.Pre m args x →
      Flat (globalenvC Klean.Testing.Ring.p) (CFundef.Internal Klean.Testing.RingSrc.fn_mask_slot) m args → ∀ n,
      Wp (c := { S := S, p := Klean.Testing.Ring.p, hS := hS, hge := hge, E := fun _ => True,
                 E_mono := fun _ hn => hn })
        (maskSpec.Post x args m) n E0
        (.Callstate (CFundef.Internal Klean.Testing.RingSrc.fn_mask_slot) args .Kstop m) := by
  intro m args x hargs hflat n
  rcases hargs with ⟨hx1, hx2, hargs⟩
  dsimp [maskSpec] at x hx1 hx2
  subst hargs
  apply wp_entry_loc (f := Klean.Testing.RingSrc.fn_mask_slot)
  · show entryCheck (globalenvC Klean.Testing.Ring.p).genvCenv Klean.Testing.RingSrc.fn_mask_slot = true
    decide
  · show frameCheck (globalenvC Klean.Testing.Ring.p).genvCenv Klean.Testing.RingSrc.fn_mask_slot = true
    decide
  · rfl
  · exact hflat.1
  · intro e m₂ hL
    unfold Klean.Testing.RingSrc.fn_mask_slot
    csp_steps
    csp_simple
    csp_ret
    intro m' h1 h2
    exact ⟨rfl, rfl⟩

/-! ## Non-vacuity witnesses (preconditions are inhabited) -/

theorem clamp_pre_nonvacuous : ∃ (args : List Val) (x : Int), clampSpec.Pre Mem.empty args x :=
  ⟨[Val.Vint (Wrd.repr 32 3)], 3, ⟨by decide, rfl⟩⟩

theorem slot_pre_nonvacuous : ∃ (args : List Val) (x : Int × Int), slotSpec.Pre Mem.empty args x :=
  ⟨[Val.Vint (Wrd.repr 32 2), Val.Vint (Wrd.repr 32 4)], (2, 4),
    ⟨by decide, by decide, rfl⟩⟩

theorem mask_pre_nonvacuous : ∃ (args : List Val) (x : Int × Int), maskSpec.Pre Mem.empty args x :=
  ⟨[Val.Vint (Wrd.repr 32 7), Val.Vint (Wrd.repr 32 15)], (7, 15),
    ⟨by decide, by decide, rfl⟩⟩

end Klean.Bounds
