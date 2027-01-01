/-
Copyright 2026 Irvinwop
SPDX-License-Identifier: Apache-2.0

Vendored from https://github.com/Irvinwop/eDieSeL (commit da86efb).
Namespace relocated under `Solver.ThirdParty.EDSL.Source`; standalone `#audit_edsl`
invocations removed in favor of Leancc's repository-wide `AxiomGate`.
See THIRD_PARTY_NOTICES.md and NOTICE for attribution and license text.
-/

/- Copyright 2026 Irvinwop. SPDX-License-Identifier: Apache-2.0 -/
/- Internal control over already-bound ordinary objects. Source loop mapping,
forward-progress effects and OS refinement are separate. -/
import Solver.ThirdParty.EDSL.Source.Objects.Control.Syntax
import Solver.ThirdParty.EDSL.Source.Objects.Control.Machine
import Solver.ThirdParty.EDSL.Source.Objects.Control.Trace
import Solver.ThirdParty.EDSL.Source.Objects.Control.Frames
import Solver.ThirdParty.EDSL.Source.Objects.Control.Contracts
import Solver.ThirdParty.EDSL.Source.Objects.Control.Legacy
import Solver.ThirdParty.EDSL.Source.Objects.Control.Rules
import Solver.ThirdParty.EDSL.Source.Objects.Control.Division
import Solver.ThirdParty.EDSL.Source.Objects.Control.StructuredVC
import Solver.ThirdParty.EDSL.Source.Objects.Control.FunctionSyntax
import Solver.ThirdParty.EDSL.Source.Objects.Control.FunctionEval
import Solver.ThirdParty.EDSL.Source.Objects.Control.FunctionCompatibility
import Solver.ThirdParty.EDSL.Source.Objects.Control.FunctionContracts
import Solver.ThirdParty.EDSL.Source.Objects.Control.AnnotationRules
import Solver.ThirdParty.EDSL.Source.Objects.Control.FunctionVC
import Solver.ThirdParty.EDSL.Source.Objects.Control.ObjectFrames
import Solver.ThirdParty.EDSL.Source.Objects.Control.EntryContracts
