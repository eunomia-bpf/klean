# Leancc Engineering & Contribution Guide (`AGENTS.md`)

This file is the concise engineering guide for automated and human contributors
working inside `eunomia-bpf/leancc`. Read [`STORY.md`](STORY.md),
[`DESIGN.md`](DESIGN.md), and [`DECISIONS.md`](DECISIONS.md) before making
architectural changes.

## 1. Mission & Scope

Leancc is an automated, zero-intrusion formal modeling and verification engine
in **Lean 4 (`v4.35.0`)** targeting:

1. **Complete, bootable, unmodified Linux kernels** under `usecases/linux/`
   (all functions, inline assembly, startup/entry assembly, linked ELF images,
   and hardware interactions—never single-driver or single-path hacks).
2. **A general, scalable core verification kernel** (`extractor/` + `solver/`)
   that applies without target-specific hardcoding to C, C++, LLVM IR, JITs
   (such as `ubpf`), POSIX libraries, and future self-bootstrapping.

## 2. Repository Boundaries (Enforced by CI)

- **`extractor/` (`klean-extract`)**: frontend ingestion only (C/C++ via
  `compile_commands.json`, Clang LLVM IR SSA/CFG/DWARF, inline-assembly site
  extraction). No proof tactics or solver logic.
- **`solver/` (`klean-solve`)**: domain-agnostic formal semantics, symbolic
  interpreters, Flow solvers, ISA discharge (`x86lean` / `LNSym` / `bpflean`),
  concurrency & weak-memory logics, `Solver/ThirdParty/` vendored proof
  foundations, tactics, and `AxiomGate`.
  - Keep strict one-way layering: `Solver/Core`, `Solver/Machine`, and
    `Solver/Isa` must not import `Solver/Llvm` or `Extractor`; `Solver/Llvm`
    must not import `Solver/Isa`.
  - Zero kernel-specific symbol, struct, or driver names in `extractor/` or
    `solver/`.
- **`usecases/`**: purely declarative configs, `.toml` packs, fixtures, and
  driver scripts. **Zero `.lean` files** are permitted under `usecases/`.
- **`patches/`**: upstream bug patches discovered and verified by Leancc
  (`patches/linux/<NNN>-<slug>.patch`, etc.). **Zero `.lean` files** under
  `patches/`.

## 3. Lean Soundness & Quality Rules

- Toolchain: pinned in `lean-toolchain` (`leanprover/lean4:v4.35.0`).
- **Zero Mathlib** dependency in core Leancc.
- **Zero** `sorry`, `admit`, `native_decide`, `bv_decide`, `partial def`,
  custom `axiom`, or `opaque` in verification/proof modules.
- Every theorem registered in `.klean/AxiomCheck.lean` must depend **only** on
  standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}`.
- No checked-in generated `*Src.lean`, `*Prog.lean`, or `*Names.lean` dumps.
- No `.gitmodules` and no `"type": "path"` entries in `lake-manifest.json`.
- Target-code resilience: proofs must be produced automatically from fresh
  extraction so ordinary C/C++ changes in target projects re-verify in CI
  without rewriting manual proofs.

## 4. Reusing & Vendoring Third-Party Proof Code

Reusing existing open-source Lean 4 proof libraries is encouraged when licenses
are compatible with Apache-2.0:

- **Allowed for direct vendoring** under `solver/Solver/ThirdParty/<Name>/`:
  **Apache-2.0, MIT, BSD-2-Clause, BSD-3-Clause, ISC** (zero-Mathlib,
  `v4.35.0`-clean, standard axioms only).
- **Prohibited for direct vendoring**: GPL, AGPL, LGPL, or non-commercial
  licenses (keep external dependencies cleanly separated per `NOTICE` and
  `THIRD_PARTY_NOTICES.md`).
- **Mandatory license hygiene** for every vendored file:
  1. Preserve the upstream copyright notice and `SPDX-License-Identifier`
     header at the top of every copied file, plus upstream repo URL and commit
     SHA.
  2. Document every vendored library, pinned commit, copyright, modification
     summary, and full license text in [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)
     and [`NOTICE`](NOTICE).
  3. Register core vendored theorems in `.klean/AxiomCheck.lean` and pass
     `scripts/check_generic_only.py`.

## 5. Required Local Verification Before Opening a PR

```bash
python3 scripts/check_generic_only.py
lake build
lake build klean-extract klean-solve klean
lake env lean .klean/AxiomCheck.lean
python3 scripts/run_lean_tests.py
```

## 6. Commit & Pull Request Hygiene

- Use neutral, technical branch names (`feat/`, `fix/`, `docs/`, `refactor/`),
  commit messages, and PR titles describing the engineering change and
  verification results.
- Keep pull requests focused, small enough to review cleanly, and backed by
  reproducible command output.
- Never commit secrets, credentials, local paths, or private infrastructure
  details.

## 7. Task Granularity

Prefer cohesive vertical slices: when an issue specifies a feature, its
proofs and its tests belong together in one pull request. Keep pull requests
small enough to review cleanly, but avoid over-splitting a substantial task
into micro-PRs or single-edge-case regressions unless the sub-issue is itself
a substantial, self-contained unit of work. This is a reminder, not a rigid
gate.
