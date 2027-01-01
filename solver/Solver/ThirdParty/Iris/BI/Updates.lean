/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros, Remy Seassau, Yunsong Yang
SPDX-License-Identifier: Apache-2.0
Upstream: https://github.com/leanprover-community/iris-lean
Commit: 9a4ae0df7ea421267d6cbed9496a3845dd14e1e1
Modified for Leancc. See THIRD_PARTY_NOTICES.md.
-/
module

public import Solver.ThirdParty.Iris.BI.BI
public import Solver.ThirdParty.Iris.BI.BIBase
public import Solver.ThirdParty.Iris.BI.Classes
public import Solver.ThirdParty.Iris.BI.DerivedLaws
public import Solver.ThirdParty.Iris.BI.Notation

@[expose] public section

namespace Iris
open Iris.Std BI

/--
Basic update modality.

- `|==> P` is the basic update modality.
- `P ==∗ Q` is shorthand for `|==> P -∗ Q`.
-/
class BUpd (PROP : Type _) where
  bupd : PROP → PROP
export BUpd (bupd)

attribute [inherit_doc BUpd] BUpd.bupd
syntax "|==> " term:40 : term
syntax:25 term:26 " ==∗ " term:25 : term

macro_rules
  | `(iprop(|==>%$tk $P))   => ``($(wrapIprop tk ``BUpd.bupd) iprop($P))
  | `(iprop($P ==∗%$tk $Q)) =>
    ``(BIBase.wand iprop($P) ($(wrapIprop tk ``BUpd.bupd) iprop($Q)))
  | `($P ==∗%$tk $Q)        => ``(⊢ $P ==∗%$tk $Q)

delab_rule BUpd.bupd
  | `($_ $P) => do ``(iprop(|==> $(← unpackIprop P)))

delab_rule BIBase.wand
  | `($_ $P iprop(|==> $Q)) => do `(iprop($(← unpackIprop P) ==∗ $Q))

class BIUpdate (PROP : Type _) [BI PROP] extends BUpd PROP where
  [bupd_ne : OFE.NonExpansive (BUpd.bupd (PROP := PROP))]
  intro {P : PROP} : P ⊢ |==> P
  mono {P Q : PROP} : (P ⊢ Q) → |==> P ⊢ |==> Q
  trans {P : PROP} : |==> |==> P ⊢ |==> P
  frame_right {P R : PROP} : (|==> P) ∗ R ⊢ |==> (P ∗ R)

section BUpdLaws

variable [BI PROP] [BIUpdate PROP]

open BIUpdate

instance bupd_ne : OFE.NonExpansive (BUpd.bupd (PROP := PROP)) := BIUpdate.bupd_ne

theorem bupd_intro {P : PROP} : P ⊢ |==> P := intro

theorem bupd_mono {P Q : PROP} (h : P ⊢ Q) : |==> P ⊢ |==> Q := mono h

theorem bupd_trans {P : PROP} : |==> |==> P ⊢ |==> P := trans

theorem bupd_frame_right {P Q : PROP} : (|==> P) ∗ Q ⊢ |==> (P ∗ Q) := frame_right

theorem bupd_frame_left {P Q : PROP} : P ∗ |==> Q ⊢ |==> (P ∗ Q) := calc
  _ ⊢ |==> Q ∗ P   := sep_symm
  _ ⊢ |==> (Q ∗ P) := frame_right
  _ ⊢ |==> (P ∗ Q) := mono sep_symm

theorem bupd_wand_left {P Q : PROP} : (P -∗ Q) ∗ (|==> P) ⊢ |==> Q :=
  bupd_frame_left.trans <| mono <| wand_elim .rfl

theorem bupd_wand_right {P Q : PROP} : (|==> P) ∗ (P -∗ Q) ⊢ |==> Q :=
  sep_symm.trans bupd_wand_left

theorem bupd_sep {P Q : PROP} : (|==> P) ∗ (|==> Q) ⊢ |==> (P ∗ Q) := calc
  _ ⊢ |==> (|==> P ∗ Q) := bupd_frame_left
  _ ⊢ |==> |==> (P ∗ Q) := mono frame_right
  _ ⊢ |==> (P ∗ Q)      := trans

theorem bupd_idem {P : PROP} : (|==> |==> P) ⊣⊢ |==> P :=
  ⟨BIUpdate.trans, BIUpdate.intro⟩

theorem bupd_or {P Q : PROP} : (|==> P) ∨ (|==> Q) ⊢ |==> (P ∨ Q) :=
  or_elim (mono or_intro_l) (mono or_intro_r)

theorem bupd_and {P Q : PROP} : (|==> (P ∧ Q)) ⊢ (|==> P) ∧ (|==> Q) :=
  and_intro (mono and_elim_l) (mono and_elim_r)

theorem bupd_exist {Φ : A → PROP} : (∃ x : A, |==> Φ x) ⊢ |==> ∃ x : A, Φ x :=
  exists_elim (mono <| exists_intro ·)

theorem bupd_forall {Φ : A → PROP} :
    (|==> ∀ x, Φ x) ⊢ ∀ x, |==> Φ x :=
  forall_intro (mono <| forall_elim ·)

instance {P : PROP} [Absorbing P] : Absorbing iprop(|==> P) :=
  ⟨bupd_frame_left.trans <| mono sep_elim_right⟩

end BUpdLaws

end Iris
