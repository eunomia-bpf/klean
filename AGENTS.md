# Leancc Engineering & Contribution Guide (`AGENTS.md`)

Concise guide for automated and human contributors in `eunomia-bpf/leancc`.
Read [`STORY.md`](STORY.md), [`DESIGN.md`](DESIGN.md), and
[`DECISIONS.md`](DECISIONS.md) before making architectural changes.

## Engineering Priorities

1. **SSA-first unbounded verification.** Core algorithmic proofs (`MustReach`,
   `FrameContract`, `HeapInvariant` / `ListRep` / `TreeRep`, `ModuleCert`,
   `FieldContract`, `CounterSchedule`, `PatchEquiv`) run primarily on
   architecture-independent LLVM SSA IR; the linked-binary layer is a thin,
   generic TCB-compression bridge (`Translation`,
   `CutpointTV.Universal.transfer`, residual inline-assembly discharge), not a
   second program analysis in machine code (ADR-014).
2. **Upstream-first reuse, zero-regex policy.** Do not reinvent parsers,
   decoders, SMT solvers, or standard IR semantics when a permissive upstream
   library exists (`llvm-19-dev` C++ IR API, `pyelftools`, `capstone`,
   `z3-solver` as an untrusted proposer, `x86lean`, `LNSym`, `Iris-Lean`,
   `eDieSeL`). `import re` is prohibited for parsing LLVM IR, C, ELF,
   assembly, DWARF, or Lean source in `extractor/` and `solver/`, enforced by
   the anti-regex ratchet in `scripts/check_generic_only.py` (ADR-015).
3. **Unbounded-proof-only standard.** Only unbounded `∀` proofs checked by the
   Lean 4 kernel count as completion. Heuristic search, SMT/CHC proposers,
   and bounded or fixed-input concrete replays are untrusted speedups or
   concrete witnesses only — they never replace `∀` kernel proofs (ADR-014).
4. **Docs and issue hygiene, cohesive vertical slices.** Keep documentation,
   ADRs, and issues current with the tree; land features, their proofs, and
   their tests together in one PR. Avoid repetitive provenance-refresh PRs
   and micro-PR churn that split a single coherent change.

## Quick-Start Onboarding (5-Minute Orientation)

Prerequisites: [`elan`](https://github.com/leanprover/elan) (pins
`leanprover/lean4:v4.35.0` via `lean-toolchain`), Python 3, Clang for
extractor / ELF tests. Verify with `lean --version` and `lake --version`.
Find work: check open PRs first, then

```bash
gh issue list --state open --label status:ready
```

Architecture & module map (details: [`docs/architecture.md`](docs/architecture.md);
coverage: [`docs/whole-kernel-scoreboard.md`](docs/whole-kernel-scoreboard.md)):

| Area | Owns |
| --- | --- |
| `extractor/` | Frontend ingestion only: C/C++ via `compile_commands.json`, Clang LLVM IR SSA/CFG/DWARF, inline-assembly sites. No proof tactics or solver logic. |
| `solver/Solver/Core` | One authoritative machine semantics; everything else projects onto it. |
| `solver/Solver/Machine` | Hardware environment: `Arch/`, interrupts, devices, bus, DMA, MMU, images. |
| `solver/Solver/Isa` | ISA discharge (`x86lean` / `LNSym` / `bpflean`), assembly contracts. |
| `solver/Solver/Binary` | Linked-binary decoding and lifting. |
| `solver/Solver/Llvm` | LLVM SSA semantics, symbolic execution, UB summaries, relational equivalence. |
| `solver/Solver/Flow` | Flow-view primitives; Python Flow solver in `solver/flow/`. |
| `solver/Solver/CallGraph` | Call summaries and call-graph closure. |
| `solver/Solver/Resource` | Resource-flow lifting and composition. |
| `solver/Solver/Certificate` | Compact, kernel-checked certificates replayed over extracted artifacts. |
| `solver/Solver/EndToEnd` | End-to-end composition on top of certificates and machine semantics. |
| `usecases/` | Purely declarative configs, `.toml` packs, fixtures, driver scripts. Zero `.lean` files. |
| `patches/` | Verified upstream bug patches (`patches/linux/<NNN>-<slug>.patch`). Zero `.lean` files. |

## 1. Mission & Scope

Leancc is an automated, zero-intrusion formal modeling and verification engine
in **Lean 4 (`v4.35.0`)** targeting: (1) **complete, bootable, unmodified
Linux kernels** under `usecases/linux/` (all functions, inline assembly,
startup/entry assembly, linked ELF images, hardware interactions—never
single-driver or single-path hacks); and (2) **a general, scalable core
verification kernel** (`extractor/` + `solver/`) applying without
target-specific hardcoding to C, C++, LLVM IR, JITs (such as `ubpf`), POSIX
libraries, and future self-bootstrapping.

## 2. Repository Boundaries & Layering (Enforced by CI)

- **`extractor/` (`klean-extract`)**: frontend ingestion only (above).
- **`solver/` (`klean-solve`)**: domain-agnostic formal semantics, symbolic
  interpreters, Flow solvers, ISA discharge, concurrency & weak-memory logics,
  `Solver/ThirdParty/` vendored proof foundations, tactics, and `AxiomGate`.
  - **Strict one-way layering** (enforced by `scripts/check_generic_only.py`):
    `Core`, `Binary`, `Machine`, `Isa`, `Certificate`, `Resource`, `Llvm`, and
    `CallGraph` MUST NOT import `Solver.EndToEnd`; `Core` / `Machine` / `Isa`
    MUST NOT import `Llvm` or `Extractor`; `Llvm` MUST NOT import `Isa`.
  - Prefer extending shared modules over adding new per-property
    `EndToEnd` wrappers. Never add blocking SHA-256 acceptance gates:
    digests are provenance metadata only.
  - Zero kernel-specific symbol, struct, or driver names in `extractor/` or
    `solver/`.
- **`usecases/`**: as above. **Zero `.lean` files** permitted.
- **`patches/`**: as above. **Zero `.lean` files** permitted.

## 3. Lean Soundness & Quality Rules

- Toolchain: pinned in `lean-toolchain` (`leanprover/lean4:v4.35.0`).
- **Zero Mathlib** dependency in core Leancc.
- **Zero** `sorry`, `admit`, `native_decide`, `bv_decide`, `partial def`,
  custom `axiom`, or `opaque` in verification/proof modules.
- Every theorem registered in `.klean/AxiomCheck.lean` must depend **only** on
  standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}`.
- No checked-in generated `*Src.lean`, `*Prog.lean`, or `*Names.lean` dumps.
- No `.gitmodules` entries beyond the single opt-in, shallow LLVM fork pin at `toolchain/llvm-project` (DECISIONS.md, ADR-016), and no `"type": "path"` entries in `lake-manifest.json`.
- Target-code resilience: proofs must be produced automatically from fresh
  extraction so ordinary C/C++ changes in target projects re-verify in CI
  without rewriting manual proofs.

## 4. Reusing & Vendoring Third-Party Proof Code

Reusing existing open-source Lean 4 proof libraries is encouraged when licenses
are compatible with the MIT License:

- **Allowed for direct vendoring** under `solver/Solver/ThirdParty/<Name>/`:
  **MIT, BSD-2-Clause, BSD-3-Clause, ISC** (zero-Mathlib,
  `v4.35.0`-clean, standard axioms only).
- **Allowed as an external pinned Lake dependency** (`lakefile.toml` /
  `.lake/packages/` via `[[require]]`): **MIT, BSD, ISC, Apache-2.0**
  (e.g., `LNSym`, `Iris-Lean`, `eDieSeL`). **LGPL-2.1-or-later** is allowed
  only as a clearly documented separate pinned Lake dependency (`proofcert`),
  with full provenance in `NOTICE` and `THIRD_PARTY_NOTICES.md`.
- **Prohibited for direct vendoring**: Apache-2.0, GPL, AGPL, LGPL, or
  non-commercial licenses (keep external dependencies cleanly separated per
  `NOTICE` and `THIRD_PARTY_NOTICES.md`).
- **Prohibited**: GPL / AGPL / Non-Commercial licenses in any form.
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

Iterate with single-threaded targeted builds to avoid OOM / CPU spikes;
run the full build only once, before opening the PR:

```bash
LAKE_JOBS=1 LEAN_NUM_THREADS=1 lake build <ChangedModule>
lake env lean -j1 -DwarningAsError=true <file>
python3 scripts/check_generic_only.py
lake env lean -j1 .klean/AxiomCheck.lean
python3 scripts/check_scoreboard.py --check-git --require-git-ok
```

Focused tests for the area touched (use the relevant one, not all):

```bash
python3 tests/binary/test_translation.py
python3 tests/calls/reader_check.py
python3 tests/resource/test_tx.py
python3 usecases/busybox/ci/test_console.py
python3 scripts/run_lean_tests.py
```

Before opening the PR, also confirm the full build passes: `lake build` and
`lake build klean-extract klean-solve klean`.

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
