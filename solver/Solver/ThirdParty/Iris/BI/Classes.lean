/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Mario Carneiro
SPDX-License-Identifier: Apache-2.0
Upstream: https://github.com/leanprover-community/iris-lean
Commit: 9a4ae0df7ea421267d6cbed9496a3845dd14e1e1
Modified for Leancc. See THIRD_PARTY_NOTICES.md.
-/
module

public import Solver.ThirdParty.Iris.BI.BI

@[expose] public section

namespace Iris.BI

/-- Require that the proposition `P` is persistent. -/
class Persistent [BI PROP] (P : PROP) where
  persistent : P ⊢ <pers> P
export Persistent (persistent)

/-- Require that the proposition `P` is affine. -/
class Affine [BI PROP] (P : PROP) where
  affine : P ⊢ emp
export Affine (affine)

/-- Require that the proposition `P` is absorbing. -/
class Absorbing [BI PROP] (P : PROP) where
  absorbing : <absorb> P ⊢ P
export Absorbing (absorbing)

/-- Require that the proposition `P` is intuitionistic. -/
class Intuitionistic [BI PROP] (P : PROP) where
  intuitionistic : P ⊢ □ P
export Intuitionistic (intuitionistic)

/-- Require that the proposition `P` does not depend on the step index. -/
class Timeless [BI PROP] (P : PROP) where
  timeless : ▷ P ⊢ ◇ P

end Iris.BI
