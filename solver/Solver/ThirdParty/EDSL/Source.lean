/-
Copyright 2026 Irvinwop
SPDX-License-Identifier: Apache-2.0

Vendored from https://github.com/Irvinwop/eDieSeL (commit da86efb).
Namespace relocated under `Solver.ThirdParty.EDSL.Source`; standalone `#audit_edsl`
invocations removed in favor of Leancc's repository-wide `AxiomGate`.
See THIRD_PARTY_NOTICES.md and NOTICE for attribution and license text.
-/

/- Copyright 2026 Irvinwop. SPDX-License-Identifier: Apache-2.0 -/
-- Shared source expression/return core. Complete GNU semantics remain future work.
import Solver.ThirdParty.EDSL.Source.Memory
import Solver.ThirdParty.EDSL.Source.Syntax.Coverage
import Solver.ThirdParty.EDSL.Source.Semantics
import Solver.ThirdParty.EDSL.Source.Certificate
import Solver.ThirdParty.EDSL.Source.VCGen
import Solver.ThirdParty.EDSL.Source.VCRules
import Solver.ThirdParty.EDSL.Source.ArithmeticConversions
import Solver.ThirdParty.EDSL.Source.IntegerPromotions
import Solver.ThirdParty.EDSL.Source.IntegerCasts
import Solver.ThirdParty.EDSL.Source.IntegerArithmetic
import Solver.ThirdParty.EDSL.Source.Conditions
import Solver.ThirdParty.EDSL.Source.Unary
import Solver.ThirdParty.EDSL.Source.ComplementBits
import Solver.ThirdParty.EDSL.Source.Objects
import Solver.ThirdParty.EDSL.Source.ArithmeticContracts
import Solver.ThirdParty.EDSL.Source.ComparisonContracts
import Solver.ThirdParty.EDSL.Source.ConversionContracts
import Solver.ThirdParty.EDSL.Source.GuardContracts
import Solver.ThirdParty.EDSL.Source.UnaryContracts
import Solver.ThirdParty.EDSL.Source.Certificates
