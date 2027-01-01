/-
Copyright (c) 2026 Leancc Contributors
SPDX-License-Identifier: Apache-2.0
-/
module

public import Iris.Algebra.Excl
public import Iris.Algebra.LocalUpdates
public import Iris.Instances.UPred.Instance

namespace UPred
open Iris Iris.BI

/-- A frame-preserving resource update leaves any separate assertion available. -/
public theorem ownM_update_frame [UORA M] {x y : M} (h : x ~~> y) (R : UPred M) :
    ownM x ∗ R ⊢ |==> (ownM y ∗ R) :=
  (BI.sep_mono_left (bupd_ownM_update h)).trans bupd_frame_right

end UPred

-- Keep the ownership names exposed by the original umbrella. Upstream
-- places these laws in the root UPred namespace.
public section
namespace Iris.UPred
export _root_.UPred (ownM ownM_valid ownM_op ownM_unit ownM_update_frame
  pure_soundness later_soundness bupd_ownM_update bupd_ownM_updateP)
end Iris.UPred
