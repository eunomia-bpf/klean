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

## Structural relational replay

```bash
klean-solve equiv old.ll new.ll --pack pair.toml --json result.json
```

The pair manifest is declarative:

```toml
[equiv]
pairs = [["old_symbol", "new_symbol"]]
flow_pack = "resources.toml"
```

`flow_pack` resolves relative to the manifest and uses the existing Flow pack
schema. `--fn symbol` selects that symbol on both sides. Every selected pair
must pass a structural typed-function equality proof and two independent Flow
certificates with identical entry/exit resource states, each audited by `AxiomGate`. Missing symbols, unsupported
instructions, changed bodies and failed resource contracts return nonzero.
Proof input is generated in memory; no target-specific Lean files are needed.

The relational result is `Solver.Llvm.Equiv`: equal return-or-trap observations
for every argument list, initial runtime and fuel bound in the extracted
semantics. This first method supports integer signatures and instructions,
direct calls and ordinary control flow. It preserves SSA names and accepts
only definitionally equal bodies after replacing the function display names.
It does not establish absolute UB freedom, termination, memory-effect
refinement or concurrent livepatch transition safety. External calls use the
existing call-return oracle; resource effects come from the supplied Flow pack.
Missing call rules contribute no resource effects and remain outside that
projection's guarantee. Differing bodies can remain unproved even when their
behavior is equivalent.
