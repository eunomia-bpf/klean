# Architecture and Repository Layout

This document orients new readers to the repository: what each top-level
directory owns, how the Lean modules inside `solver/` are layered, and how a
verification result moves from raw input to a kernel-checked statement.

It is orientation only. The frozen authority for design and rules remains
[`STORY.md`](../STORY.md), [`DESIGN.md`](../DESIGN.md), and
[`DECISIONS.md`](../DECISIONS.md); where this document and those disagree,
those documents win. Facts below were checked against the files in this
checkout (`git ls-tree --name-only HEAD`, `ls solver/Solver/`, `lakefile.toml`,
and the frozen documents). Measured coverage numbers live in
[`whole-kernel-scoreboard.md`](whole-kernel-scoreboard.md), not here.

Leancc is a formal modeling and verification engine in Lean 4
(`leanprover/lean4:v4.35.0`, pinned in `lean-toolchain`). It has two core
parts — an extractor that reads unmodified C, LLVM IR, and assembly, and a
solver that checks formal models and certificates — plus a small set of
foundation, umbrella, target-pack, and test directories around them.

## 1. Top-level directory map

| Directory | Role | Kind |
| --- | --- | --- |
| `extractor/` | Front-end ingestion only: C via ProofCert Csyntax and build databases, Clang LLVM IR SSA/CFG/DWARF, and inline-assembly sites, with content-addressed fingerprints. Builds the `klean-extract` executable (`Extractor.Main`). No proof search, no solver logic. | Core |
| `solver/` | Formal semantics, symbolic interpreters, Flow solvers, ISA discharge (`x86lean` / `LNSym`), concurrency and lifecycle logics, tactics, and `AxiomGate`. Builds the `klean-solve` executable (`Solver.Main`). Zero target-specific symbol, struct, or driver names. | Core |
| `Klean/` | Umbrella `klean` executable (`Klean.CLI`) over the two core parts, plus backward-compatible `Klean.*` exports kept for existing consumers (see `DECISIONS.md`, ADR-011). | Umbrella / foundation |
| `EnvSpec/` | Typed external-symbol contracts and pack schemas: `Posix`, `LinuxKernel`, hardware specs, flow and assembly contracts. Contracts are tagged `verified` or `assumed`. | Foundation |
| `usecases/` | Purely declarative target packs — `linux/`, `musl/`, `busybox/` — as `.toml` packs, profiles, and driver scripts. Zero `.lean` files are permitted here. | Target packs |
| `c/` | C harnesses and verbatim-logic extracts used by proofs and falsification scripts (for example `ring.c`, `posix.c`, `kernel/`). | C harnesses |
| `examples/` | Runnable examples and CI fixtures: `ring/`, `multi/`, `flow/`, `asm/`, `ci/`, `downstream/`. | Examples |
| `tests/` | Test suites: Lean files elaborated by `scripts/run_lean_tests.py` and Python checkers under topic directories (`extractor/`, `llvm/`, `flow/`, `binary/`, `callgraph/`, …). | Tests |
| `docs/` | This guide, the [`whole-kernel-scoreboard.md`](whole-kernel-scoreboard.md) coverage ledger, the [`ssa-counter-return.md`](ssa-counter-return.md) case study, and the machine-readable ledgers indexed in §7. | Documentation |
| `scripts/` | Repository guards and runners: `check_generic_only.py` (generic-only and no-generated-dumps guard), `run_lean_tests.py`, `check_conformance.py`. | Tooling |
| `.klean/` | Audit gate for the repository's own proof bundle: `AxiomCheck.lean`, `Specs.lean`, `Proofs.lean`, `manifest.json`. Every registered theorem must depend only on `{propext, Classical.choice, Quot.sound}`. | Audit gate |
| `.github/` | CI workflows (`ci.yml`, `pick-runner.yml`). | CI |
| `patches/` | Verified upstream bug fixes as unified diffs, indexed in `patches/README.md`. Zero `.lean` files are permitted here. | Patches |

Root files worth knowing: `lakefile.toml` declares four Lean libraries
(`Solver`, `EnvSpec`, `Extractor`, `Klean`) and three executables
(`klean-extract`, `klean-solve`, `klean`); `lean-toolchain` pins the Lean
version; `AGENTS.md` states the engineering boundaries; `NOTICE` and
`THIRD_PARTY_NOTICES.md` carry license attribution.

Two separation rules cut across the map:

- `extractor/` and `solver/` are strictly separated: the extractor ingests,
  the solver proves. Proof tactics and solver logic do not belong in
  `extractor/`; ingestion does not belong in `solver/`.
- `usecases/` and `patches/` stay declarative and diff-only respectively.
  Hand-written per-target Lean models under `usecases/` are prohibited and
  rejected by `scripts/check_generic_only.py`.

## 2. Inside `solver/Solver/`

The solver library is organized as one directory per concern, plus top-level
files for the entry points and cross-cutting checkers:

| Namespace | Contents (checked in this tree) |
| --- | --- |
| `Core/` | One authoritative machine semantics: `Platform`, `State` (`MachineState`), `Event`, `Effect`, `Step`, `Trace` / refinement, `View`, `Contract`. All other analyses project onto this semantics. |
| `Machine/` | Hardware execution environment: `Arch/` (`X86`, `Arm`), `Interrupt/`, `Device/`, `Bus`, `DMA/`, `IOMMU`, `MMU`, `Image`. Parameterized by declarative specs; no driver or vendor names. |
| `Llvm/` | LLVM SSA semantics, `poison`/`freeze`, loops, memory, symbolic execution, UB summaries, and relational equivalence. |
| `Isa/` | ISA discharge against `x86lean` (x86-64) and `LNSym` (ARM64), including assembly contracts and discharge lemmas. |
| `Resource/` | Resource-flow lifting and composition: `Compose`, `FlowLift`, `Nested`, `Shared`, `Transformer`, and the `MoverBridge` to vendored concurrency logic. |
| `Lifecycle/` | Parameterized lifecycle protocol checking (`alloc`, `attach`, `lookup`, `release`, `detach`, `rcuFree`) with `no_uaf`, `no_dangling_ref`, and progress properties. |
| `Binary/` | Linked-binary decoding and lifting: `Artifact`, `Decode`, `BlockLift`, `Control`, `Forward`, and related linked-range checkers. |
| `CallGraph/` | Call summaries and call-graph closure: `Linked`, `IndirectTarget`, `ObjectFrame`, `Ownership`, budgets. |
| `Certificate/` | Compact, kernel-checked certificates replayed over the extracted artifacts (flow, linked-array, linked-port, cutpoint, footprint, and more). |
| `EndToEnd/` | End-to-end composition on top of certificates and the machine semantics: boot, dispatch, step bounds, read/write exclusion, access order, refinement, and linked-block properties. |
| `Flow/` | Flow view primitives: `Edge`, `Projection`. The Python Flow solver lives in `solver/flow/` (`solve.py`, `cache.py`, `summary.py`, …). |
| `Tactics/` | Reusable proof tactics: `BitArith`, `NonVacuity`, `Steps`, `StructField`. |
| `ThirdParty/` | Vendored permissive-license foundations; see §3. |
| `Iris/` | A single separation-logic adequacy bridge (`Adequacy.lean`). |

Top-level `solver/Solver/*.lean` files include `AxiomGate.lean` (the
zero-trust axiom audit), `CLI.lean` and `Main.lean` (the `klean-solve`
entry point), `FlowCheck.lean`, and `BPF.lean` / `BpfLean.lean` /
`BpfLeanReal.lean` (BPF runtime models). Python support code sits beside the
Lean code in `solver/flow/`, `solver/isa/`, and `solver/llvm/`.

## 3. Intended one-way layering

The intended dependency direction inside `solver/Solver/` is:

```text
Core
  -> Machine / Llvm / Isa / Resource / Lifecycle
  -> Binary / CallGraph
  -> Certificate
  -> EndToEnd
```

Lower layers must not depend on higher ones; `EndToEnd` composes certificates
that are checked against `Binary` / `CallGraph` results, which rest on the
machine, LLVM, ISA, resource, and lifecycle views of `Core`. The hard
invariants stated in `DESIGN.md` and `AGENTS.md` are narrower and are the
ones enforced by review today:

- `Solver/Core`, `Solver/Machine`, and `Solver/Isa` must not import
  `Solver/Llvm` or `Extractor`.
- `Solver/Llvm` must not import `Solver/Isa`.

The full chain above is the consolidation target. Open work that moves the
tree toward it includes:

- **#1015** — unify the `Linked*` binary checkers into a shared decoded-CFG
  calculus.
- **#1016** — wire the `ReducedProduct` fixed-point engine, with loop
  widening and indexed proofs, into the Linux / musl / BusyBox sweeps.
- **#1017** — build shared object-sensitive memory/alias and
  separation-logic interprocedural summaries.
- **#1020** — property-directed SSA-to-binary translation validation and
  parametric inline-assembly binary binding.

### `ThirdParty/` provenance

`Solver/ThirdParty/` holds audited, zero-Mathlib, Lean `v4.35.0`-clean proof
libraries under permissive licenses, each keeping its upstream copyright and
SPDX header, pinned commit, and modification summary in
[`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md) and
[`NOTICE`](../NOTICE):

| Library | License | Upstream |
| --- | --- | --- |
| `MoverLogic/` | MIT | `stephenfreund/MoverLogicLeanProof` |
| `EDSL` (pinned Lake dependency in `lakefile.toml`) | Apache-2.0 | `Irvinwop/eDieSeL` |
| `MachCSL/` | MIT | `mit-pdos/xv6iris` |

Iris-Lean itself is a Lake dependency pinned in `lakefile.toml`; the local
`Solver/ThirdParty/Iris.lean` module derives a framed ownership update from
it. GPL, AGPL, LGPL, and non-commercial licenses are never vendored directly.

## 4. End-to-end verification pipeline

Verification proceeds in four property-relative stages. A result is reported
at the highest stage it actually reaches; a lower-stage pass never implies a
higher one (`DECISIONS.md`, ADR-010; definitions in `STORY.md` §4):

| Stage | Meaning |
| --- | --- |
| `Extracted` | Syntax, CFG/SSA, DWARF layout, and inline-assembly sites extracted from the exact build database. |
| `LocallyCertified` | An isolated local certificate (Flow, value/memory, dispatch, protocol, progress, relational, ISA) replayed in Lean and audited by `AxiomGate`. |
| `ConditionallyMachineVerified` | Connected to `Solver.Core.MachineSemantics` through a checked projection, simulation, or refinement theorem, under an explicit, finite list of residual assumptions appearing in the theorem premises. |
| `ClosedForProperty` | Transitive callee contracts and relevant hardware/ISA obligations discharged for a named property and exact build artifact, shrinking the residual list to the irreducible hardware, platform, and tool assumptions. |

Flow of a run, in short:

1. **Ingest.** `klean-extract` reads the build database and source tree and
   emits extracted artifacts (Csyntax, LLVM IR SSA/CFG, DWARF layouts,
   assembly sites) plus content-addressed fingerprints. Nothing is proved
   here.
2. **Check.** `klean-solve` (and the `klean` umbrella) replays certificates
   from the extracted artifacts against declarative `.toml` packs and
   `EnvSpec/` contracts, producing Flow verdicts and assembly obligations.
3. **Audit.** `AxiomGate` checks that every registered theorem depends only
   on `{propext, Classical.choice, Quot.sound}`; `scripts/check_generic_only.py`
   rejects target-specific hardcoding and checked-in generated dumps.
4. **Report.** Results are recorded per property in
   [`whole-kernel-scoreboard.md`](whole-kernel-scoreboard.md), counting each
   stage separately.

## 5. Quick start

Prerequisites: Lean 4 `v4.35.0` (via `lean-toolchain`) and Rust for the
ProofCert exporter, as described in the README "Build" section.

```sh
# Generic-only guard: no target-specific hardcoding, no generated dumps
python3 scripts/check_generic_only.py

# Targeted builds of the three executables
lake build klean-extract klean-solve klean

# Full build
lake build

# Axiom audit over the registered theorems
lake env lean .klean/AxiomCheck.lean

# Lean test suite (elaborates every file under tests/)
python3 scripts/run_lean_tests.py
```

CI additionally runs `python3 -m unittest tests.scripts.test_check_generic_only`
and the topic Python checkers under `tests/`; see `.github/workflows/ci.yml`.

## 6. SSA-first verification and the thin binary bridge

Core algorithmic verification runs primarily on architecture-independent
LLVM SSA IR — `MustReach`, `FrameContract`, `HeapInvariant` / `ListRep` /
`TreeRep`, `ModuleCert`, `FieldContract`, `CounterSchedule`, and
`PatchEquiv` — so data-structure, control-flow, and contract reasoning stays
generic across targets and ISAs. The linked-binary layer is a thin, generic
TCB-compression bridge only: `Translation`, `CutpointTV.Universal.transfer`,
and residual inline-assembly discharge carry SSA-level obligations across the
SSA-to-binary boundary instead of duplicating program analysis in machine
code (DECISIONS.md, ADR-014). Only unbounded `∀` proofs checked by the Lean 4
kernel count as completion; heuristic search, SMT/CHC proposers, and bounded
or fixed-input concrete replays are untrusted speedups or concrete witnesses
only. Integration is upstream-first — the `llvm-19-dev` C++ IR API,
`pyelftools`, `capstone`, `z3-solver` as an untrusted proposer, `x86lean`,
`LNSym`, `Iris-Lean`, and `eDieSeL` — and regular expressions are prohibited
for parsing LLVM IR, C, ELF, assembly, DWARF, or Lean source in `extractor/`
and `solver/`, enforced by the anti-regex ratchet in
`scripts/check_generic_only.py` (ADR-015). Unmodified loadable kernel modules
are certified by `ModuleCert`; confirmed upstream bug fixes live as verified
patches under `patches/`.

## 7. Machine-readable ledgers

Committed, machine-readable verification ledgers under `docs/` (regenerate
them from the solvers; do not hand-edit):

| Ledger | Records |
| --- | --- |
| [`cutpoint-tv-ledger.json`](cutpoint-tv-ledger.json) | Cutpoint translation-validation (`CutpointTV`) certificates for extracted LLVM function bodies. |
| [`field-contract-ledger.json`](field-contract-ledger.json) | Field-level dispatch contracts: receiver slots, SSA call ordinals, and memory/label frames. |
| [`indirect-scc-ledger.json`](indirect-scc-ledger.json) | Indirect-call target and strongly-connected-component closure for linked artifacts. |
| [`lkm-module-cert-ledger.json`](lkm-module-cert-ledger.json) | `ModuleCert` records for unmodified loadable kernel modules. |
| [`runtime-callback-closure-ledger.json`](runtime-callback-closure-ledger.json) | Runtime callback closure: installed callbacks resolved to distinct callees. |
| [`cross-layer-unbounded-ledger.json`](cross-layer-unbounded-ledger.json) | Cross-layer unbounded results linking write cutpoints to installed instruction fragments. |
| [`tv-identity-ledger.json`](tv-identity-ledger.json) | Translation-validation identity keys (entry PCs, ELF symbol table and index, membership bits). |
| [`whole-kernel-scoreboard.md`](whole-kernel-scoreboard.md) | Property-relative coverage ledger: `Extracted` / `LocallyCertified` / `ConditionallyMachineVerified` / `ClosedForProperty` counts per property. |
| [`consolidation-loc-audit.md`](consolidation-loc-audit.md) | Consolidation audit: comparable source-line counts for merged checkers and module ceilings. |

## 8. Where a change belongs

| Change | Belongs in |
| --- | --- |
| New ingestion format, build-database handling, DWARF or assembly-site extraction | `extractor/` |
| New semantics, view, solver, ISA discharge, or tactic | `solver/` |
| New external-symbol contract or hardware/pack schema | `EnvSpec/` |
| New target, `.toml` pack, or sweep driver | `usecases/<target>/` (declarative only) |
| New C harness or verbatim-logic extract | `c/` |
| New Lean or Python test | `tests/` |
| Verified upstream bug fix | `patches/<target>/<NNN>-<slug>.patch` |
| New registered theorem | also in `.klean/AxiomCheck.lean` |
