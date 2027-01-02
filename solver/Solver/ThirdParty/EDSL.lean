/-
Copyright 2026 Irvinwop
SPDX-License-Identifier: Apache-2.0

Vendored from https://github.com/Irvinwop/eDieSeL (commit da86efb).
Namespace relocated under `Solver.ThirdParty.EDSL`; standalone `#audit_edsl`
invocations removed in favor of Leancc's repository-wide `AxiomGate`.
See THIRD_PARTY_NOTICES.md and NOTICE for attribution and license text.
-/

import Solver.ThirdParty.EDSL.Concurrency.C23Atomic
import Solver.ThirdParty.EDSL.Concurrency.TSOWord
import Solver.ThirdParty.EDSL.Concurrency.Linearizability
import Solver.ThirdParty.EDSL.Concurrency.Linearizability.Batch
import Solver.ThirdParty.EDSL.Concurrency.CallTrace
import Solver.ThirdParty.EDSL.Concurrency.CallTrace.Invocations
import Solver.ThirdParty.EDSL.Concurrency.AtomicCalls
import Solver.ThirdParty.EDSL.Concurrency.ModuloCounter
import Solver.ThirdParty.EDSL.Concurrency.ModuloCounter.Relabel
import Solver.ThirdParty.EDSL.ELF.Format
import Solver.ThirdParty.EDSL.ELF.Loader
import Solver.ThirdParty.EDSL.OS.AddressSpace
import Solver.ThirdParty.EDSL.WordMath.Average
import Solver.ThirdParty.EDSL.WordMath.BinarySearch
import Solver.ThirdParty.EDSL.WordMath.BinarySearch.Transitions
import Solver.ThirdParty.EDSL.WordMath.BinarySearch.Word
import Solver.ThirdParty.EDSL.WordMath.Multiplication
import Solver.ThirdParty.EDSL.WordMath.Parity
import Solver.ThirdParty.EDSL.WordMath.Popcount
import Solver.ThirdParty.EDSL.WordMath.Rotation
import Solver.ThirdParty.EDSL.WordMath.Scalar
import Solver.ThirdParty.EDSL.WordMath.Signum
import Solver.ThirdParty.EDSL.WordMath.Triangular
import Solver.ThirdParty.EDSL.WordMath.Triangular32
import Solver.ThirdParty.EDSL.WordMath.TriangularCountdown
