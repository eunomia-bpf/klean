/-
Copyright 2026 Irvinwop
SPDX-License-Identifier: Apache-2.0

Vendored from https://github.com/Irvinwop/eDieSeL (commit da86efb).
Namespace relocated under `Solver.ThirdParty.EDSL.Source`; standalone `#audit_edsl`
invocations removed in favor of Leancc's repository-wide `AxiomGate`.
See THIRD_PARTY_NOTICES.md and NOTICE for attribution and license text.
-/

/- Copyright 2026 Irvinwop. SPDX-License-Identifier: Apache-2.0 -/
-- Declared objects, finite programs and internal control share the expression
-- engine. Source mapping, memory representation and OS refinement remain open.
import Solver.ThirdParty.EDSL.Source.Objects.Model
import Solver.ThirdParty.EDSL.Source.Objects.Effects
import Solver.ThirdParty.EDSL.Source.Objects.Access
import Solver.ThirdParty.EDSL.Source.Objects.AccessContracts
import Solver.ThirdParty.EDSL.Source.Objects.LifecycleContracts
import Solver.ThirdParty.EDSL.Source.Objects.PureEmbedding
import Solver.ThirdParty.EDSL.Source.Objects.StateSyntax
import Solver.ThirdParty.EDSL.Source.Objects.ReadOrder
import Solver.ThirdParty.EDSL.Source.Objects.StateEval
import Solver.ThirdParty.EDSL.Source.Objects.Protocol
import Solver.ThirdParty.EDSL.Source.Objects.StateVC
import Solver.ThirdParty.EDSL.Source.Objects.BlockEval
import Solver.ThirdParty.EDSL.Source.Objects.BlockVC
import Solver.ThirdParty.EDSL.Source.Objects.BlockContracts
import Solver.ThirdParty.EDSL.Source.Objects.BlockEquations
import Solver.ThirdParty.EDSL.Source.Objects.ObjectWP
import Solver.ThirdParty.EDSL.Source.Objects.ParameterContracts
import Solver.ThirdParty.EDSL.Source.Objects.ExpressionReadOrder
import Solver.ThirdParty.EDSL.Source.Objects.CopyIncrement
import Solver.ThirdParty.EDSL.Source.Objects.ExpressionVC
import Solver.ThirdParty.EDSL.Source.Objects.Control
