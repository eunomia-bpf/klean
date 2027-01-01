/-
Copyright (c) 2026 Leancc Contributors
SPDX-License-Identifier: Apache-2.0
-/
module

public import Solver.ThirdParty.Iris.Algebra.Excl
public import Solver.ThirdParty.Iris.Algebra.LocalUpdates
public import Solver.ThirdParty.Iris.BI.Instances
public import Solver.ThirdParty.Iris.Instances.UPred.Instance

/-!
# Iris separation logic

The BI laws, ordered resource algebras and their step-indexed predicates
support framing and resource updates. A machine-level application still
needs an interpretation of resources and a proof that steps preserve it.
See THIRD_PARTY_NOTICES.md for the scope of this subset.
-/

namespace Iris.UPred
open BI

/-- A frame-preserving resource update leaves any separate assertion available. -/
public theorem ownM_update_frame [UORA M] {x y : M} (h : x ~~> y) (R : UPred M) :
    ownM x ∗ R ⊢ |==> (ownM y ∗ R) :=
  (BI.sep_mono_left (bupd_ownM_update h)).trans bupd_frame_right

end Iris.UPred
