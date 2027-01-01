/-
Copyright (c) 2026 Massachusetts Institute of Technology
SPDX-License-Identifier: MIT
Upstream: https://github.com/mit-pdos/xv6iris (MachCSL/KApply.lean)
Commit: 5cb9df992c45829f6210b3e4176962d7b7a4c408
-/
import Iris.ProofMode

/-! Reassemble a rule premise after removing two adjacent spatial hypotheses. -/
namespace MachCSL
open Iris Iris.BI

theorem kapply_gen {PROP : Type _} [BI PROP] {e e1 e2 B C Res P W : PROP} (rule : P ⊢ W)
    (h1 : e ⊣⊢ e1 ∗ B) (h2 : e1 ⊣⊢ e2 ∗ C) (perm : (Res ∗ C) ∗ B ⊢ P) (h : e2 ⊢ Res) :
    e ⊢ W :=
  h1.mp.trans ((sep_mono_left (h2.mp.trans (sep_mono_left h))).trans (perm.trans rule))

theorem kperm_base {PROP : Type _} [BI PROP] {B C R : PROP} : (R ∗ C) ∗ B ⊢ B ∗ (C ∗ R) := by
  iintro ⟨⟨HR, HC⟩, HB⟩
  isplitl [HB]
  · iexact HB
  isplitl [HC]
  · iexact HC
  iexact HR

theorem kperm_step {PROP : Type _} [BI PROP] {A X Y B C : PROP} (h : (X ∗ C) ∗ B ⊢ Y) :
    ((A ∗ X) ∗ C) ∗ B ⊢ A ∗ Y := by
  refine Entails.trans ?_ (sep_mono_right h)
  iintro ⟨⟨⟨HA, HX⟩, HC⟩, HB⟩
  isplitl [HA]
  · iexact HA
  isplitl [HX HC]
  · isplitl [HX]
    · iexact HX
    iexact HC
  iexact HB

end MachCSL
