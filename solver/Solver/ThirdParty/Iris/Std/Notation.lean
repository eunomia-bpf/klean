/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alvin Tang
SPDX-License-Identifier: Apache-2.0
Upstream: https://github.com/leanprover-community/iris-lean
Commit: 9a4ae0df7ea421267d6cbed9496a3845dd14e1e1
Modified for Leancc. See THIRD_PARTY_NOTICES.md.
-/
module

public meta import Solver.ThirdParty.Iris.Std.DelabRule

namespace Iris.Std
open Lean PrettyPrinter Delaborator

public meta section

/--
  A generic delaborator for `Std.Tele.tforall`, `Std.Tele.texist`,
  `BIBase.forall`, `BIBase.exist`, `BI.tforall` and `BI.texist`.
  Unlike the notations in Iris-Rocq, there is no eta-expansion for
  non-lambda expressions (e.g. `tforall Φ`). This intends to be consistent with Lean.
-/
def delabQuant
    (arity : Nat) (fn : Term → DelabM Term)
    (termCreator : Ident → TSyntaxArray `ident → Term → DelabM Term)
    (collapseFunction : Term → Option (Ident × TSyntaxArray `ident × Term)) : Delab := do
  -- No delaboration when `pp.notation` is set as `false`
  guard <| ← getPPOption getPPNotation
  -- No delaboration when `pp.explicit` is set as `true`
  guard <| !(← getPPOption getPPExplicit)
  withOverApp arity do
    -- No delaboration for non-lambda expressions (e.g., `tforall Φ`)
    guard (← SubExpr.getExpr).appArg!.isLambda
    SubExpr.withAppArg <| withBindingBodyUnusedName fun x => do
      let body ← fn (← delab)
      -- Nested quantifiers are collapsed (e.g. `∀ x, ∀ y, P x y` as `∀ x y, P x y`)
      match collapseFunction body with
      | some (y, ys, Ψ) => termCreator ⟨x⟩ (#[y] ++ ys) Ψ
      | none            => termCreator ⟨x⟩ #[] body

end

end Std

end Iris
