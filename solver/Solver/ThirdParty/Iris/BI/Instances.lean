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

public import Solver.ThirdParty.Iris.BI.Classes
public import Solver.ThirdParty.Iris.BI.DerivedLaws
public import Solver.ThirdParty.Iris.BI.Extensions
public import Solver.ThirdParty.Iris.BI.BI
public import Solver.ThirdParty.Iris.Std.Classes

@[expose] public section

namespace Iris.BI
open Iris.Std
open BI

-- Intuitionistic
instance emp_intuitionistic [BI PROP] : Intuitionistic iprop(emp : PROP) where
  intuitionistic := intuitionistically_emp.2

instance and_intuitionistic [BI PROP] (P Q : PROP) [Intuitionistic P] [Intuitionistic Q] :
    Intuitionistic iprop(P ∧ Q) where
  intuitionistic := (and_mono intuitionistic intuitionistic).trans intuitionistically_and.2

instance or_intuitionistic [BI PROP] (P Q : PROP) [Intuitionistic P] [Intuitionistic Q] :
    Intuitionistic iprop(P ∨ Q) where
  intuitionistic := (or_mono intuitionistic intuitionistic).trans intuitionistically_or_mpr

instance exists_intuitionistic [BI PROP] (Φ : α → PROP) [∀ x, Intuitionistic (Φ x)] :
    Intuitionistic iprop(∃ x, Φ x) where
  intuitionistic := (exists_mono fun _ => intuitionistic).trans intuitionistically_exists_mpr

instance sep_intuitionistic [BI PROP] (P Q : PROP) [Intuitionistic P] [Intuitionistic Q] :
    Intuitionistic iprop(P ∗ Q) where
  intuitionistic := (sep_mono intuitionistic intuitionistic).trans intuitionistically_sep_mpr

instance intuitionistically_intuitionistic [BI PROP] (P : PROP) : Intuitionistic iprop(□ P) where
  intuitionistic := intuitionistically_idem.2

instance intuitionisticallyIf_true_intuitionistic [BI PROP] (P : PROP) : Intuitionistic iprop(□?true P)
  := inferInstanceAs (Intuitionistic iprop(□ P))

end BI

end Iris
