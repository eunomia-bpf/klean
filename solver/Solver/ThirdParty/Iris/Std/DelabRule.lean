/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König
SPDX-License-Identifier: Apache-2.0
Upstream: https://github.com/leanprover-community/iris-lean
Commit: 9a4ae0df7ea421267d6cbed9496a3845dd14e1e1
Modified for Leancc. See THIRD_PARTY_NOTICES.md.
-/
module

public import Lean.PrettyPrinter.Delaborator
public import Lean.Parser.Term
public meta import Lean.Parser.Term

public meta section

namespace Iris.Std
open Lean Lean.Macro

-- macro for adding unexpanders for function applications
open Lean.Parser.Term in
def matchAlts' := leading_parser matchAlts

syntax "delab_rule" ident matchAlts' : command
macro_rules
  | `(delab_rule $f $[| $p => $s]*) => do
    let f := f.getId
    if f.isAnonymous then
      throwUnsupported
    let f ← match ← Macro.resolveGlobalName f with
      | [(name, [])] => pure name
      | _           => throwUnsupported

    if p.any fun t : TSyntax _ ↦ t matches `(`($$_)) then
      `(@[app_unexpander $(mkIdent f)]
        meta def unexpand : Lean.PrettyPrinter.Unexpander
          $[| $p => $s]*)
    else
      `(@[app_unexpander $(mkIdent f)]
        meta def unexpand : Lean.PrettyPrinter.Unexpander
          $[| $p => $s]*
          | _ => throw ())

end Std

end Iris
