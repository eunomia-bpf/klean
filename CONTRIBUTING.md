# Contributing to `klean`

Read [DECISIONS.md](DECISIONS.md) before opening a pull request.

## Mandatory Rules
1. **Generic modeling and automatic solvers only** (ADR-001): do not add hand-written `.lean` files under `usecases/`, hand-copied CFG graphs, checked-in generated `*Src.lean` ASTs, or repetitive manual per-function WP proofs.
2. **Respect top-level separation** (ADR-002): extraction lives in `extractor/` (`klean-extract`); modeling, solving, and checking live in `solver/` (`klean-solve`).
3. **Pass all gates before opening a PR**:
   ```bash
   python3 scripts/check_generic_only.py
   lake build Solver EnvSpec Extractor Klean klean-extract klean-solve klean
   lake env lean .klean/AxiomCheck.lean
   ```
