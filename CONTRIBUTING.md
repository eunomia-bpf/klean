# Contributing to Leancc (`eunomia-bpf/leancc`)

Thank you for your interest in contributing to **Leancc**! We welcome community
pull requests covering generic solver capabilities, LLVM/C/C++/ISA modeling,
extractor improvements, permissive-license proof library integrations, CI/test
coverage, documentation, and verified upstream bug patches.

Before opening a pull request, please read [`AGENTS.md`](AGENTS.md),
[`DESIGN.md`](DESIGN.md), and [`DECISIONS.md`](DECISIONS.md).

## Getting Started & Picking an Issue

```bash
git clone https://github.com/eunomia-bpf/leancc.git && cd leancc
elan default leanprover/lean4:v4.35.0   # or let lean-toolchain pin it
lean --version && lake --version        # verify the toolchain
```

Check open PRs first to avoid duplicating in-flight work, then browse ready
work with `gh issue list --state open --label status:ready`. Link your PR to
the issue with `Fixes #N` (closes it on merge) or `Refs #N` (related only).

## Contribution License (Inbound = Outbound MIT License)

Leancc is licensed under the **MIT License** ([`LICENSE`](LICENSE)).

Any contribution submitted to this repository is licensed under the MIT
License. No separate Contributor License Agreement (CLA) is required.

By submitting a pull request, you confirm that:
1. You have the right to submit the work under the MIT License; and
2. Any third-party code included in your contribution complies with the
   Third-Party License Policy below and carries complete upstream copyright and
   SPDX license headers.

## Third-Party Proof Reuse & License Policy

We encourage reusing high-quality open-source Lean 4 proof foundations instead
of reinventing settled theory.

| License | Direct Vendoring (`solver/Solver/ThirdParty/`) | External Pinned Lake Dependency (`lakefile.toml` / `.lake/packages/`) |
|---|---|---|
| **MIT** | Allowed | Allowed |
| **BSD-2-Clause / BSD-3-Clause / ISC** | Allowed | Allowed |
| **Apache-2.0** | Not allowed | Allowed (e.g., `LNSym`, `Iris-Lean`, `eDieSeL`) |
| **LGPL-2.1-or-later** | Not allowed (do not copy into `solver/`) | Allowed only as a clearly documented separate pinned Lake dependency (e.g., `proofcert`), with full provenance in `NOTICE` & `THIRD_PARTY_NOTICES.md` |
| **GPL / AGPL / Non-Commercial** | Not allowed | Not allowed |

Direct vendoring is limited to MIT-compatible licenses (MIT, BSD-2-Clause,
BSD-3-Clause, ISC) that are zero-Mathlib, `v4.35.0`-clean, and standard
axioms only.

When vendoring permissive-license code into `solver/Solver/ThirdParty/<Name>/`:
- Preserve the upstream copyright line and `SPDX-License-Identifier` header at
  the top of every copied file, noting the upstream URL, pinned commit SHA, and
  any adaptation made.
- Update [`NOTICE`](NOTICE) and [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)
  with full attribution and license text.
- Ensure the vendored code builds cleanly on `leanprover/lean4:v4.35.0` with
  zero Mathlib, zero `sorry`/`admit`/`bv_decide`/`native_decide`/`partial def`,
  and standard axioms `{propext, Classical.choice, Quot.sound}` only.

## Mandatory Engineering Rules

1. **Generic modeling and automatic solvers only** (ADR-001): do not add
   hand-written `.lean` files under `usecases/` or `patches/`, hand-copied CFG
   graphs, checked-in generated `*Src.lean` ASTs, kernel-specific symbol
   hardcoding in `extractor/` or `solver/`, or single-driver/single-path hacks.
2. **Respect top-level separation** (ADR-002): extraction lives in `extractor/`
   (`klean-extract`); modeling, solving, and checking live in `solver/`
   (`klean-solve`).
3. **Respect one-way layering** (enforced by `scripts/check_generic_only.py`):
   `Core`, `Binary`, `Machine`, `Isa`, `Certificate`, `Resource`, `Llvm`, and
   `CallGraph` must not import `Solver.EndToEnd`; `Core` / `Machine` / `Isa`
   must not import `Llvm` or `Extractor`; `Llvm` must not import `Isa`.
4. **Pass all local and CI gates before requesting merge** (iterate with
   single-threaded targeted builds to avoid OOM / CPU spikes):
   ```bash
   LAKE_JOBS=1 LEAN_NUM_THREADS=1 lake build <ChangedModule>
   lake env lean -j1 -DwarningAsError=true <file>
   python3 scripts/check_generic_only.py
   lake env lean -j1 .klean/AxiomCheck.lean
   python3 scripts/check_scoreboard.py --check-git --require-git-ok
   python3 scripts/run_lean_tests.py
   ```
   Plus a full `lake build` and `lake build klean-extract klean-solve klean`
   before opening the PR; use the focused test for the area touched (e.g.
   `tests/binary/test_translation.py`, `tests/calls/reader_check.py`,
   `tests/resource/test_tx.py`, `usecases/busybox/ci/test_console.py`).

## Pull Request & Review Process

- Open a pull request against `main` with a clear technical summary, the
  commands you ran to verify it, and links to any related issues.
- Prefer cohesive vertical slices over micro-PRs: keep a feature, its proofs
  and its tests together in one pull request unless a sub-issue is a
  substantial, self-contained unit of work. This is a reminder, not a
  rigid gate.
- Maintainers review PRs promptly with the goal of helping community
  contributions land cleanly. Once review feedback is addressed and CI checks
  pass, maintainers squash-merge the PR into `main`.
