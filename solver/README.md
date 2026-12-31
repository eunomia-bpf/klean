# `solver/` — Generic Formal Modeling, Solvers, and Kernel Checkers

Command: **`klean-solve`** (or **`klean solve`**).

This top-level component contains all reusable formal semantics, automatic solvers, abstract interpreters, relational equivalence checkers, hardware ISA discharge, generic WP tactics, and `AxiomGate`. Per [DECISIONS.md](../DECISIONS.md):

- **Owns**:
  - `solver/Solver/Flow.lean`, `solver/flow/{solve,cache,summary}.py` — Generic multi-resource Flow invariant solver and total Lean kernel checker.
  - `solver/Solver/Llvm/` — Total LLVM SSA memory/execution semantics, UB summaries, abstract interpretation, and relational equivalence (`old` vs `new`).
  - `solver/Solver/Isa/`, `solver/isa/discharge.py` — Hardware ISA discharge against `x86lean` (x86-64) and `LNSym` (ARM64).
  - `solver/Solver/Lifecycle/` — Generic parameterized concurrent/lifecycle protocol checker.
  - `solver/Solver/Tactics/` — Reusable automated proof/WP tactics (leveraging Lean 4.35 `grind`/`omega`, zero `native_decide`).
  - `solver/Solver/AxiomGate.lean` — Zero-trust kernel axiom audit (`propext`, `Classical.choice`, `Quot.sound` only).
- **Prohibited**: hand-written per-module/per-function target models, hardcoded project symbols, or `partial def` in verification checkers.

## CLI Usage

```bash
lake build klean-solve
.lake/build/bin/klean-solve --help
.lake/build/bin/klean-solve flow --work-dir <ir> --out <certs>
.lake/build/bin/klean-solve cache --work-dir <ir> --cache <db>
.lake/build/bin/klean-solve asm <sites.jsonl> --json <report.json>
```
