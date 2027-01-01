/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros, Mario Carneiro, Viet Anh Nguyen, Janine Lohse
SPDX-License-Identifier: Apache-2.0
Upstream: https://github.com/leanprover-community/iris-lean
Commit: 9a4ae0df7ea421267d6cbed9496a3845dd14e1e1
Modified for Leancc. See THIRD_PARTY_NOTICES.md.
-/
module

public import Solver.ThirdParty.Iris.BI.Updates
public import Solver.ThirdParty.Iris.Algebra.OFE
public import Solver.ThirdParty.Iris.Algebra.CMRA
public import Solver.ThirdParty.Iris.Algebra.UPred
public import Solver.ThirdParty.Iris.Algebra.Updates

@[expose] public section

section UPredInstance

open Iris BI ORA

namespace Iris.UPred

variable [UORA M]

section bidefs

protected def Entails (P Q : UPred M) : Prop := ∀ n (x : ValidAt M n), P n x → Q n x

protected def pure (p : Prop) : UPred M where
  holds _ _ := p
  mono h _ _ := h

protected def and (P Q : UPred M) : UPred M where
  holds n x := P n x ∧ Q n x
  mono HPQ Hle Hn := ⟨P.mono HPQ.1 Hle Hn, Q.mono HPQ.2 Hle Hn⟩

protected def or (P Q : UPred M) : UPred M where
  holds n x := P n x ∨ Q n x
  mono
  | .inl H, Hle, Hn => .inl (P.mono H Hle Hn)
  | .inr H, Hle, Hn => .inr (Q.mono H Hle Hn)

/-- Implication quantifies over the resources above `x` in the order
(Rocq closes under the extension inclusion instead). -/
protected def imp (P Q : UPred M) : UPred M where
  holds n x := ∀ {n'} (x' : ValidAt M n'), x.val ≼ₒ{n'} x'.val → n' ≤ n → P n' x' → Q n' x'
  mono H Hle Hn := fun x' Hxle Hnle HP =>
    H x' (ordN_trans (Hle.le Hnle) Hxle) (Nat.le_trans Hnle Hn) HP

protected def sForall (Ψ : UPred M → Prop) : UPred M where
  holds n x := ∀ p, Ψ p → p n x
  mono a a_1 a_2 p a_3 := p.mono (a p a_3) a_1 a_2

protected def sExists (Ψ : UPred M → Prop) : UPred M where
  holds n x := ∃ p, Ψ p ∧ p n x
  mono := fun ⟨p, HΨ, Hp⟩ Hv Hn => ⟨p, HΨ, p.mono Hp Hv Hn⟩

protected def eq [OFE O] (o1 o2 : O) : UPred M where
  holds n _ := o1 ≡{n}≡ o2
  mono H1 _ H2 := H1.le H2

/-- Separation splits a resource *below* `x` (`x1 • x2 ≼ₒ{n} x`), not `x` itself as in Rocq
(`x ≡{n}≡ x1 • x2`); for the extension order the two are equivalent, and this form is
monotone for any order. -/
protected def sep (P Q : UPred M) : UPred M where
  holds n x := ∃ x1 x2 : M, ∃ (H : x1 • x2 ≼ₒ{n} x.val),
    P n ⟨x1, validN_op_left (validN_of_ordN H x.property)⟩
    ∧ Q n ⟨x2, validN_op_right (validN_of_ordN H x.property)⟩
  mono := fun ⟨x₁, x₂, Hx, HP, HQ⟩ Hm Hn =>
    ⟨x₁, x₂, (Hx.le Hn).trans Hm, P.mono HP (ordN_refl x₁) Hn, Q.mono HQ (ordN_refl x₂) Hn⟩

protected def wand (P Q : UPred M) : UPred M where
  holds n x := ∀ n' x', n' ≤ n → (H : ✓{n'} (x.val • x'))
    → P n' ⟨x', validN_op_right H⟩ → Q n' ⟨x • x', H⟩
  mono H Hm Hn _ _ Hn' Hv HP := by
    refine Q.mono_unpacked (validN_of_ordN (op_monoN_left_ord _ (Hm.le Hn')) Hv) Hv ?_
      (op_monoN_left_ord _ (ordN_of_ordN_le Hn' Hm)) .refl
    exact H _ _ (Nat.le_trans Hn' Hn) ?_ HP

protected def plainly (P : UPred M) : UPred M where
  holds n _ := P n ⟨unit, unit_validN⟩
  mono H _ Hn := P.mono H (ordN_refl unit) Hn

protected def persistently (P : UPred M) : UPred M where
  holds n x := P n ⟨core x, validN_core x.property⟩
  mono H Hx Hn := P.mono H (core_ordN_core Hx) Hn

protected def later (P : UPred M) : UPred M where
  holds n x := match n with | 0 => True | Nat.succ n' => P n' (x.le (Nat.le_succ _))
  mono {n₁ n₂} := by
    cases n₁ <;> cases n₂ <;> simp
    exact fun H Hx Hn => P.mono H (ordN_of_ordN_succ Hx) Hn

def ownM (m : M) : UPred M where
  holds n x := m ≼ₒ{n} x
  mono H Hle Hn := (H.le Hn).trans Hle

def cmraValid {A} [ORA A] (a : A) : UPred M where
  holds n _ := ✓{n} a
  mono hv _ le := validN_of_le le hv

def bupd (Q : UPred M) : UPred M where
  holds n x := ∀ k yf, k ≤ n → ✓{k} (x.val • yf)
    → ∃ x', ∃ H : ✓{k} (x' • yf), Q k ⟨x', validN_op_left H⟩
  mono HQ Hx Hn k yf Hk Hyf :=
    HQ k yf (Nat.le_trans Hk Hn) (validN_of_ordN (op_monoN_left_ord yf (Hx.le Hk)) Hyf)

/-- `emp` holds at exactly the resources above the unit, i.e. `emp = ownM unit`. -/
protected def emp : UPred M := ownM unit

end bidefs

instance persistently_ne : OFE.NonExpansive UPred.persistently (α := UPred M) where
  ne _ _ _ H _ _ Hn Hx := H _ _ Hn (validN_core Hx)

instance later_contractive : OFE.Contractive UPred.later (α := UPred M) where
  distLater_dist {n x y} Hl :=
    match n with
    | 0 => by
      intro _ _ Hle _
      simp only [Nat.le_zero_eq] at Hle; subst Hle; simp_all [UPred.later]
    | n + 1 => fun
      | 0 => by simp [UPred.later]
      | n' + 1 => fun _ Hn' Hx' => Hl _ Hn' _ _ .refl (validN_succ Hx')

instance ownM_ne : OFE.NonExpansive (ownM : M → UPred M) where
  ne _ _ _ H _ _ Hn _ := OFE.Dist.ordN (OFE.Dist.le H Hn) .rfl

instance {A} [ORA A] : OFE.NonExpansive (cmraValid : A → UPred M) where
  ne _ _ _ H _ _ Hn _ := (H.le Hn).validN

instance bupd_ne : OFE.NonExpansive (bupd : UPred M → UPred M) where
  ne _ _ _ Hx _ _ Hm _ := by
    constructor
    · intro H k yf Hk Hyf
      rcases (H k yf Hk Hyf) with ⟨x', ⟨Hx'1, Hx'2⟩⟩
      refine ⟨x', ⟨Hx'1, ?_⟩⟩
      refine uPred_holds_ne ?_ k.le_refl (validN_op_left Hx'1) _ Hx'2
      exact OFE.Dist.le Hx.symm (Nat.le_trans Hk Hm)
    · intro H k yf Hk Hyf
      rcases (H k yf Hk Hyf) with ⟨x', ⟨Hx'1, Hx'2⟩⟩
      refine ⟨x', ⟨Hx'1, ?_⟩⟩
      refine uPred_holds_ne ?_ k.le_refl (validN_op_left Hx'1) _ Hx'2
      exact OFE.Dist.le Hx (Nat.le_trans Hk Hm)

instance : BIBase (UPred M) where
  Entails      := UPred.Entails
  emp          := UPred.emp
  pure         := UPred.pure
  and          := UPred.and
  or           := UPred.or
  imp          := UPred.imp
  sForall      := UPred.sForall
  sExists      := UPred.sExists
  sep          := UPred.sep
  wand         := UPred.wand
  persistently := UPred.persistently
  later        := UPred.later

instance uPred_entails_preorder : Std.IsPreorder (UPred M) where
  le_refl _ _ _ H := H
  le_trans _ _ _ H1 H2 _ _ Hv := H2 _ _ <| H1 _ _ Hv

theorem uPred_entails_lim {cP cQ : Chain (UPred M)} (H : ∀ n, cP n ⊢ cQ n) :
    IsCOFE.compl cP ⊢ IsCOFE.compl cQ := by
  intros n Hv HP
  refine uPred_holds_ne IsCOFE.conv_compl n.le_refl _ Hv.property ?_
  refine H _ _ Hv ?_
  exact uPred_holds_ne IsCOFE.conv_compl.symm n.le_refl _ Hv.property HP

instance : BI (UPred M) where
  entails_refl := uPred_entails_preorder.le_refl _
  entails_trans := uPred_entails_preorder.le_trans _ _ _
  equiv_iff {_ _} := by
    rw [OFE.eq_dist]
    constructor <;> intro HE
    · exact ⟨fun n ⟨x, Hv⟩ H => (HE n n x .refl Hv).mp H,
             fun n ⟨x, Hv⟩ H => (HE n n x .refl Hv).mpr H⟩
    · intro n n' x _ p
      exact ⟨fun H => HE.1 n' ⟨x, p⟩ H, fun H => HE.2 n' ⟨x, p⟩ H⟩
  and_ne.ne _ _ _ H _ _ H' _ _ Hn' Hv' := by
    constructor <;> intro H <;> rcases H with ⟨H1, H2⟩
    · constructor
      · exact (H _ _ Hn' Hv').mp H1
      · exact (H' _ _ Hn' Hv').mp H2
    · constructor
      · exact (H.symm _ _ Hn' Hv').mp H1
      · exact (H'.symm _ _ Hn' Hv').mp H2
  or_ne.ne _ _ _ H _ _ H' _ _ Hn' Hv := by
    constructor <;> intro H'' <;>  rcases H'' with H'' | H''
    · left; exact (H _ _ Hn' Hv).mp H''
    · right; exact (H' _ _ Hn' Hv).mp H''
    · left; exact (H.symm _ _ Hn' Hv).mp H''
    · right; exact (H'.symm _ _ Hn' Hv).mp H''
  imp_ne.ne _ _ _ H _ _ H' _ _ Hn' Hv := by
    constructor <;> intro Hi n' x' Hle Hn'' H''
    · refine (H' _ _ (Nat.le_trans Hn'' Hn') x'.property).mp ?_
      refine Hi _ Hle Hn'' ?_
      exact (H _ _ (Nat.le_trans Hn'' Hn') x'.property).mpr H''
    · refine (H' _ _ (Nat.le_trans Hn'' Hn') x'.property).mpr ?_
      refine Hi _ Hle Hn'' ?_
      exact (H _ _ (Nat.le_trans Hn'' Hn') x'.property).mp H''
  sep_ne.ne _ _ _ H _ _ H' _ _ Hn' Hv := by
    constructor <;> intro Hi <;> rcases Hi with ⟨z1, z2, H1, H2, H3⟩
    · refine ⟨z1, z2, H1, (H _ _ Hn' ?_).mp H2, (H' _ _ Hn' ?_).mp H3⟩
      · exact validN_op_left (validN_of_ordN H1 Hv)
      · exact validN_op_right (validN_of_ordN H1 Hv)
    · refine ⟨z1, z2, H1, (H _ _ Hn' ?_).mpr H2, (H' _ _ Hn' ?_).mpr H3⟩
      · exact validN_op_left (validN_of_ordN H1 Hv)
      · exact validN_op_right (validN_of_ordN H1 Hv)
  wand_ne.ne _ _ _ H _ _ H' _ _ Hn' Hv := by
    constructor <;> intro HE n x Hn Hv H''
    · refine (H' _ _ (Nat.le_trans Hn Hn') Hv).mp ?_
      refine HE _ _ Hn Hv ?_
      exact (H _ _ (Nat.le_trans Hn Hn') (validN_op_right Hv)).mpr H''
    · refine (H' _ _ (Nat.le_trans Hn Hn') Hv).mpr ?_
      refine HE _ _ Hn Hv ?_
      exact (H _ _ (Nat.le_trans Hn Hn') (validN_op_right Hv)).mp H''
  persistently_ne := persistently_ne
  later_ne := inferInstanceAs (OFE.NonExpansive UPred.later)
  sForall_ne := fun ⟨HR1, HR2⟩ n' _ Hn' Hx' => by
    constructor
    · intro H p Hp
      let ⟨p', Hp', Hp'eq⟩ := HR2 p Hp
      exact (Hp'eq n' _ Hn' Hx').mp (H _ Hp')
    · intro H p Hp
      let ⟨p', Hp', Hp'eq⟩ := HR1 p Hp
      exact (Hp'eq n' _ Hn' Hx').mpr (H _ Hp')
  sExists_ne := fun ⟨HR1, HR2⟩ n' _ Hn' Hx' => by
    constructor <;> rintro ⟨p, Hp, H⟩
    · let ⟨p', Hp', Hp'eq⟩ := HR1 p Hp
      exact ⟨p', Hp', (Hp'eq n' _ Hn' Hx').mp H⟩
    · let ⟨p', Hp', Hp'eq⟩ := HR2 p Hp
      exact ⟨p', Hp', (Hp'eq n' _ Hn' Hx').mpr H⟩
  pure_intro P _ _ _ := P
  pure_elim' I n x P := I P n x trivial
  and_elim_l _ _ I := I.1
  and_elim_r _ _ I := I.2
  and_intro H1 H2 _ Hv H := ⟨H1 _ Hv H, H2 _ Hv H⟩
  or_intro_l _ _ H := .inl H
  or_intro_r _ _ H := .inr H
  or_elim H1 H2 _ Hv := fun
    | .inl H => H1 _ Hv H
    | .inr H => H2 _ Hv H
  imp_intro I _ _ HP _ Hv Hin Hle HQ := I _ Hv ⟨UPred.mono _ HP Hin Hle, HQ⟩
  imp_elim H' _ Hv := fun ⟨HP, HQ⟩ =>
    H' _ Hv HP Hv (ordN_refl _) .refl HQ
  sForall_intro H _ _ Hp _ HΨ := H _ HΨ _ _ Hp
  sForall_elim HΨ _ _ H := H _ HΨ
  sExists_intro H _ _ Hp := ⟨_, H, Hp⟩
  sExists_elim H _ Hv := fun ⟨_, HΨ, H'⟩ => H _ HΨ _ Hv H'
  sep_mono H1 H2 _ _ :=
    fun ⟨x1, x2, HE, Hx1, Hx2⟩ => ⟨x1, x2, HE, H1 _ _ Hx1, H2 _ _ Hx2⟩
  emp_sep {P} := by
    constructor
    · intro _ _ ⟨x1, x2, HE, Hx1, H⟩
      exact P.mono H ((ordN_op_right_of_unit_ordN x2 Hx1).trans HE) .refl
    · intro _ x H
      exact ⟨_, _, unit_left_id.dist.to_ordN, ordN_refl unit, H⟩
  sep_symm _ _ := fun ⟨x1, x2, HE, HP, HQ⟩ => ⟨x2, x1, ordN_of_dist_of_ordN op_commN HE, HQ, HP⟩
  sep_assoc_l n x := fun ⟨x1, x2, Hx, ⟨y1, y2, Hy, h1, h2⟩, h3⟩ => by
    refine ⟨y1, y2 • x2, ?_, h1, y2, x2, .rfl, h2, h3⟩
    calc y1 • (y2 • x2) ≡{n}≡ (y1 • y2) • x2 := op_assocN
         _              ≼ₒ{n} x1 • x2 := op_monoN_left_ord x2 Hy
         _              ≼ₒ{n} x.val := Hx
  wand_intro H _ x HP _ x' Hn _ HQ :=
    H _ _ ⟨x, x', .rfl, UPred.mono _ HP .rfl Hn, HQ⟩
  wand_elim H n x := fun ⟨y1, y2, Hy, HP, HQ⟩ => by
    have Hv := validN_of_ordN Hy x.property
    refine UPred.mono (x1 := ⟨y1 • y2, Hv⟩) _ ?_ Hy .refl
    exact H n ⟨y1, validN_op_left Hv⟩ HP _ y2 .refl Hv HQ
  persistently_mono H _ x H' := H _ ⟨_, validN_core x.property⟩ H'
  persistently_idem_2 {P} _ x H := by
    refine P.mono H ?_ .refl
    refine (ordN_iff_right ?_).mpr (ordN_refl _)
    exact (core_idem x.val).dist
  persistently_emp_2 _ _ _ := unit_ordN_core _
  persistently_and_2 {P Q} := uPred_entails_preorder.le_refl iprop(<pers> P ∧ <pers> Q)
  persistently_absorb_l {P Q} _ _ := fun ⟨x1, x2, H1, H2, _⟩ =>
    P.mono H2 ((core_op_mono_ord x1 x2).ordN.trans (core_ordN_core H1)) .refl
  persistently_and_l _ x H := ⟨core x, x, (core_op x.val).dist.to_ordN, H⟩
  later_mono H := fun
    | 0, _ => id
    | _+1, x => H _ ⟨_, validN_succ x.property⟩
  later_intro {P} := fun
    | 0, _, _ => trivial
    | _+1, _, Hp => P.mono Hp (ordN_refl _) (Nat.le_add_right ..)
  later_sForall_2 {Ψ} := fun
    | 0, _, _ => trivial
    | _+1, _, H => fun _ => by
      exact H _ ⟨_, rfl⟩ _ (ordN_refl _) .refl
  later_sExists_false := fun
    | 0, _, _ => .inl trivial
    | _+1, x, ⟨p', Hp', H⟩ => by
      refine .inr ⟨later p', ⟨p', ?_⟩, H⟩
      ext n x; exact and_iff_right Hp'
  later_sep {_ _} := by
    constructor <;> rintro (_ | n) x ⟨x1, x2, H1, H2, H3⟩
    · exact ⟨unit, x, unit_left_id.dist.to_ordN, trivial, trivial⟩
    · let ⟨y1, y2, H1', H2', H3'⟩ := op_extend_ord (validN_succ x.property) H1
      exact ⟨y1, y2, H1',
        (uPred_ne (m₁ := ⟨_, _⟩) (m₂ := ⟨_, _⟩) H2').mpr H2,
        (uPred_ne (m₁ := ⟨_, _⟩) (m₂ := ⟨_, _⟩) H3').mpr H3⟩
    · trivial
    · exact ⟨x1, x2, H1.succ, H2, H3⟩
  later_persistently := ⟨fun | 0, _ | _+1, _ => id, fun | 0, _ | _+1, _ => id⟩
  later_false_em {P} := fun
    | 0, _, _ => .inl trivial
    | _+1, _, H => .inr @fun | 0, _, Hx'le, _, _ => P.mono H Hx'le (Nat.zero_le _)

theorem persistently_elim [IncOrd M] {P : UPred M} : <pers> P ⊢ P :=
  fun _ _ H => P.mono H core_ord_self.ordN .refl

instance : BIPersistentlyForall (UPred M) where
  persistently_sForall_2 _ _ x h p hp := h _ ⟨p, rfl⟩ x (ordN_refl _) .refl hp

instance : BIPersistentlyExist (UPred M) where
  persistently_sExists_1 _ _ _ := fun ⟨p, HΨ, H⟩ => by
    refine ⟨iprop(<pers> p), ⟨p, ?_⟩, H⟩
    ext; exact and_iff_right HΨ

instance : BILaterContractive (UPred M) where
  toContractive := later_contractive

instance [IncOrd M] (P : UPred M) : Affine P where
  affine _ _ _ := ordN_unit

instance [IncOrd M] : BIAffine (UPred M) := ⟨by infer_instance⟩

instance : BUpd (UPred M) := ⟨bupd⟩

instance : OFE.NonExpansive (BUpd.bupd (PROP := UPred M)) := bupd_ne

instance : BIUpdate (UPred M) where
  intro {P} _ x HP _ _ Hn H := ⟨_, ⟨H, P.mono HP (ordN_refl x.val) Hn⟩⟩
  mono Himp _ _ HP k yf Hn H := by
    rcases HP k yf Hn H with ⟨x', Hx1, Hx2⟩
    exact ⟨x', ⟨Hx1, Himp k ⟨x', validN_op_left Hx1⟩ Hx2⟩⟩
  trans _ _ H k yf Hx Hyf :=
    let ⟨x', Hx', Hx''⟩ := H k yf Hx Hyf
    Hx'' k yf k.le_refl Hx'
  frame_right {_ R} _ _ := fun ⟨x1, x2, Hx, HP, HR⟩ k yf Hk Hyf => by
    have L : ✓{k} x1 • (x2 • yf) :=
      validN_of_ordN (ordN_of_dist_of_ordN op_assocN (op_monoN_left_ord yf (Hx.le Hk))) Hyf
    let ⟨x', Hx'1, Hx'2⟩ := HP k (x2 • yf) Hk L
    refine ⟨x' • x2, op_assocN.validN.1 Hx'1, x', x2, .rfl, Hx'2, ?_⟩
    exact R.mono HR (ordN_refl x2) Hk

theorem ownM_valid (m : M) : ownM m ⊢ cmraValid m := fun _ h hp => hp.validN h.property

theorem ownM_op (m1 m2 : M) : ownM (m1 • m2) ⊣⊢ ownM m1 ∗ ownM m2 :=
  ⟨fun _ _ H => ⟨m1, m2, H, ordN_refl m1, ordN_refl m2⟩,
   fun _ _ ⟨_, _, H, H1, H2⟩ => (op_monoN_ord H1 H2).trans H⟩

theorem ownM_always_invalid_elim (m : M) (H : ∀ n, ¬✓{n} m) : cmraValid m ⊢@{UPred M} False :=
  fun n _ => H n

theorem ownM_unit [IncOrd M] P : P ⊢ □ ownM (unit : M) :=
  fun _ x _ => ⟨ordN_unit, unit_ordN_core x.val⟩

theorem persistently_ownM_core (a : M) : ownM a ⊢ <pers> ownM (core a) := fun _ _ => core_ordN_core

theorem intuitionistically_ownM_core [IncOrd M] (m : M) : ownM m ⊢ □ ownM (core m) :=
  fun _ _ h => ⟨ordN_unit, core_ordN_core h⟩

instance {a : M} : Persistent (ownM (core a)) where
  persistent := by
    refine .trans (persistently_ownM_core _) ?_
    refine persistently_mono ?_
    exact (congrArg ownM (core_idem a)).to_bi.mp

theorem bupd_ownM_updateP (x : M) (Φ : M → Prop) :
  (x ~~>: Φ) → ownM x ⊢ |==> ∃ y, ⌜Φ y⌝ ∧ ownM y := by
  intro Hup _ _ Hx k yf Hk Hyf
  let ⟨y, HΦy, Hyv⟩ := Hup k (some yf) (validN_of_ordN (op_monoN_left_ord yf (Hx.le Hk)) Hyf)
  exact ⟨y, Hyv, iprop(⌜Φ y⌝ ∧ ownM y), ⟨y, rfl⟩, HΦy, ordN_refl y⟩

theorem pure_soundness : (⊢ (⌜P⌝ : UPred M)) → P := (· 0 ⟨unit, unit_validN⟩ (ordN_refl unit))

theorem later_soundness : (⊢ ▷ P) → ⊢@{UPred M} P :=
  fun HP n _ H => P.mono (HP n.succ ⟨unit, unit_validN⟩ (ordN_refl unit)) H .refl

section derived

/-
## Ported from base_logic/derived.v
-/

theorem intuitionistically_ownM (a : M) [CoreId a] : □ ownM a ⊣⊢ ownM a :=
  ⟨intuitionistically_elim, fun _ _ h =>
    ⟨ordN_trans (ordN_unit (x := a)) h, core_eqv_self a ▸ core_ordN_core h⟩⟩

theorem ownM_ord_mono {a b : M} (hinc : b ≼ₒ a) : ownM a ⊢ ownM b :=
  fun n _ ha => ordN_trans (ordN_of_ord n hinc) ha

theorem ownM_mono [IncOrd M] {a b : M} (hinc : b ≼ a) : ownM a ⊢ ownM b :=
  ownM_ord_mono (IncOrd.inc_ord hinc)

theorem ownM_unit_emp : ownM unit ⊣⊢@{UPred M} emp := .rfl

theorem ownM_unit' [IncOrd M] : ownM unit ⊣⊢@{UPred M} True := ownM_unit_emp.trans true_emp.symm

theorem bupd_ownM_update {x y : M} (hupd : x ~~> y) : ownM x ⊢ |==> ownM y := by
  refine (bupd_ownM_updateP x (y = ·) (UpdateP.of_update hupd)).trans ?_
  exact BIUpdate.mono (exists_elim fun z => pure_elim_left fun hyz => hyz ▸ .rfl)

instance ownM_persistent (a : M) [CoreId a] : Persistent (ownM a) where
  persistent := by
    refine (persistently_ownM_core a).trans ?_
    refine persistently_mono ?_
    simp only [core_eqv_self, BIBase.Entails.rfl]

end derived
end Iris.UPred

end UPredInstance
