/-
Copyright 2026 Irvinwop
SPDX-License-Identifier: Apache-2.0

Vendored from https://github.com/Irvinwop/eDieSeL (commit da86efb).
Namespace relocated under `Solver.ThirdParty.EDSL`; standalone `#audit_edsl`
invocations removed in favor of Leancc's repository-wide `AxiomGate`.
See THIRD_PARTY_LICENSES.md and NOTICE for attribution and license text.
-/

import Solver.ThirdParty.EDSL.Concurrency.C23Atomic.Coherence
import Solver.ThirdParty.EDSL.Concurrency.C23Atomic.ReleaseSequence
import Solver.ThirdParty.EDSL.Concurrency.C23Atomic.OrderCoherence
import Solver.ThirdParty.EDSL.Concurrency.C23Atomic.Check
import Solver.ThirdParty.EDSL.Concurrency.C23Atomic.Weakening

/-!
Finite atomic-only C23 event-graph constraints for relaxed/acquire/release
operations. These source-level constraints are separate from the checked
machine scheduler and its uniform-word TSO trace refinement. See
`docs/c23-atomic-events.md` for the precise subset and mapping obligations.
-/
