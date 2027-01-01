/-
Copyright (c) 2024 Cormac Flanagan and Stephen N. Freund
SPDX-License-Identifier: MIT

Vendored from https://github.com/stephenfreund/MoverLogicLeanProof (commit 316ecc9).
Namespace relocated under `Solver.ThirdParty.MoverLogic` with Lean v4.35.0 compatibility fixes.
See THIRD_PARTY_LICENSES.md for the full MIT license text.
-/

/-
  Mover Logic — a Lean 4 formalization of
  "Mover Logic: A Concurrent Program Logic for Reduction and Rely-Guarantee
  Reasoning" (Flanagan & Freund, ECOOP 2024).

  Modules:
    * `MoverLogic.Effects`  — Piece 1: effect algebra + DFA reduction theorem
    * `MoverLogic.Language` — Piece 2: MML syntax and operational semantics
    * `MoverLogic.Specs`    — Piece 3: mover specifications and validity
    * `MoverLogic.Logic`    — Piece 4: the mover-logic proof system
    * `MoverLogic.Soundness`— Piece 5: soundness statement and proofs
    * `MoverLogic.Reduction`, `MoverLogic.ReductionThm`
                            — the Reduction theorem's commutation layer:
                              state-level, then thread-indexed / trace-composable
    * `MoverLogic.PostCommit`— Post-Commit Termination (size metric + progress)
-/
import Solver.ThirdParty.MoverLogic.Effects
import Solver.ThirdParty.MoverLogic.Language
import Solver.ThirdParty.MoverLogic.Specs
import Solver.ThirdParty.MoverLogic.Logic
import Solver.ThirdParty.MoverLogic.Canonical
import Solver.ThirdParty.MoverLogic.Prefix
import Solver.ThirdParty.MoverLogic.Soundness
import Solver.ThirdParty.MoverLogic.Instrumented
import Solver.ThirdParty.MoverLogic.Preservation
import Solver.ThirdParty.MoverLogic.Reduction
import Solver.ThirdParty.MoverLogic.ReductionThm
import Solver.ThirdParty.MoverLogic.PostCommit
import Solver.ThirdParty.MoverLogic.Assembly
