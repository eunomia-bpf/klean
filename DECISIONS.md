# Architectural Decisions

This document defines hard architectural boundaries for `klean`. All contributions and CI checks enforce these rules.

See [docs/REQUIREMENTS_ALLOWLIST.md](docs/REQUIREMENTS_ALLOWLIST.md) for the explicit allowlist and verbatim record of project requirements.

## ADR-001: Generic Modeling and Automatic Solvers Only (Prohibition on Hand-Written Per-Target Models and Proofs)

**Status:** Mandatory (enforced by CI via `scripts/check_generic_only.py`)

### Rule
`klean` is a **generic, domain-agnostic C / LLVM IR / assembly formal verification engine**. Every verification capability MUST be built as a reusable model, abstract interpreter, symbolic VC generator, or certificate verifier whose soundness is proved **once** inside `solver/`, driven by declarative configuration packs (`.toml` / `EnvSpec/`).

### Explicitly Prohibited
1. **No hand-written per-target Lean models under `usecases/`**: Do not commit bespoke state machines, resource trace lists, or custom transition systems for individual kernel modules, subsystems, or applications.
2. **No hand-copied CFG block indices or manual helper tables**: Do not copy LLVM/C basic block numbers or manual `Helper` effect lists into Lean files to patch over functions that the automatic solver cannot yet discharge.
3. **No hand-unfolded per-function WP proof walls**: Do not write 100+ lines of repetitive manual stepping per small C function. Build reusable reflective VCG / WP tactics (`solver/Solver/Tactics/`) backed by kernel-checked automation (`grind`, `omega`, abstract interpretation).
4. **No checked-in generated C/LLVM AST dumps**: Do not commit generated `*Src.lean`, `*Prog.lean`, `*Names.lean`, or multi-MB `.ll`/`.json` dumps into Git. Extraction is ephemeral and CI-first.
5. **No coupling to kernel-specific or target-specific code and data structures in `extractor/` or `solver/`**:
   - NEVER hardcode target-specific struct definitions or field offsets (e.g. `task_struct`, `mm_struct`, `vm_area_struct`, `bpf_ringbuf`), symbol names (`_raw_spin_lock`, `mmput`, `copy_from_user`), driver/vendor names, error-pointer ranges (`-4095..-1`), address-space numbers (`addrspace(1)`), stack limits, or build macros (`CONFIG_PREEMPT_RT`, `BTF_ID_FLAGS`) inside `extractor/` or `solver/`.
   - Recover struct layouts, field names, and offsets automatically from Clang LLVM IR `%struct.*` definitions and DWARF debug metadata.
   - Parameterize every target convention (`err_ptr_range`, `untrusted_addrspaces`, `stack_limit_bytes`, resource effects, device specs, and symbol tags) strictly via external declarative `.toml` packs.

### Required Workflow When a Target Fails Automatic Verification
When a real C or kernel function fails automatic checking:
1. Record the gap honestly as open in the measurement report.
2. Upgrade the **generic solver** in `solver/` (and/or declarative pack schema in `EnvSpec/`) with a general soundness theorem connected to `Solver.Core`.
3. Re-run the generic pipeline so every downstream target (`usecases/linux`, `ubpf`, general C libraries) benefits automatically without hand-written per-target Lean code.

---

## ADR-002: Strict Top-Level Separation of Extractor and Solver

**Status:** Mandatory (enforced by CI via `scripts/check_generic_only.py`)

`klean` separates extraction and solving into **two top-level directories** and **two standalone CLI commands**:

| Component | Top-Level Directory | Standalone Command | Umbrella Subcommand | Responsibility |
| --- | --- | --- | --- | --- |
| **Extractor** | `extractor/` | `klean-extract` | `klean extract` | Parse unmodified C / `compile_commands.json` / Clang LLVM IR / DWARF / inline assembly; emit canonical typed IR, CFG, layouts, ASM sites, and artifact hashes. **Zero proof search or target hardcoding.** |
| **Solver** | `solver/` | `klean-solve` | `klean solve` | Unified kernel-hardware execution semantics (`Solver.Core`), hardware & language models (`Machine`/`Lang`), sound analysis views, reflective certificate checkers, semantic composition, ISA discharge (`x86lean`/`LNSym`), generic WP tactics, and `AxiomGate`. **Zero target-specific hardcoding.** |

- The umbrella command `klean verify` strictly pipelines `extractor/` -> `solver/`.
- The legacy `tools/` directory is retired and prohibited.

---

## ADR-003: Unified Property Classes Over One Authoritative Semantics

Every use case (whole-kernel Linux subsystems/drivers/`.ko`/livepatches/`kfunc`, `ubpf` JIT/VM, general C libraries) is verified through reusable, sound-once views targeting the same `Solver.Core` machine semantics:

1. **Resource, Execution-Context & Concurrency Safety** (object-aware locks/RCU/refcounts/IRQ state, sleep-in-atomic absence, rely-guarantee interference);
2. **Value, Memory & Initialization Safety** (`poison`/`freeze`-accurate arithmetic/shift UB-freedom, bounds/null/`ERR_PTR`, initialization, taint/address-space boundaries);
3. **Hardware-Software & Lifecycle Safety** (interrupt delivery/masking, MMIO/PIO protocols, autonomous Device DMA & IOMMU ownership, MMU/TLB shootdown, arbitrary-N protocol refinement);
4. **Relational Equivalence, Progress & ISA Refinement** (old-vs-new contextual refinement for livepatches/refactors, well-founded termination under fairness assumptions, real `x86lean`/`LNSym` ISA discharge).

---

## ADR-004: Trust Base and Repository Hygiene

- Lean `v4.35.0`, zero Mathlib, zero `"type": "path"` entries in `lake-manifest.json`, zero external kernel Git submodules — except the single opt-in, shallow, pinned LLVM fork submodule at `toolchain/llvm-project` (ADR-016).
- Allowed axioms strictly `{propext, Classical.choice, Quot.sound}` — zero `sorry`, `admit`, `native_decide`, `bv_decide`, `opaque`, or custom `axiom` outside `Klean/AxiomSelftest.lean`, and zero `partial def` in verification semantics or checkers.

---

## ADR-005: Confirmed Upstream Bug Fixes Live Strictly in `patches/`

- Upstream source trees (such as the read-only Linux kernel checkout) are never mutated to silence findings.
- Confirmed real bugs discovered by `klean-extract` + `klean-solve` are maintained as standard unified diffs under `patches/<target>/` (indexed in `patches/README.md`) with reproducible before/after verification commands.
- Zero `.lean` files are permitted under `patches/` (enforced by `scripts/check_generic_only.py`).

---

## ADR-006: One Authoritative Execution Semantics

**Status:** Mandatory (v2.0)

- All verified safety, refinement, and progress properties MUST ultimately interpret one shared parameterized kernel-hardware execution semantics (`Solver.Core.MachineSemantics` / `Step` / `Reachable`).
- Specialized fast abstractions (Flow CFG, Value/Memory abstract domains, Lifecycle protocols, ISA instruction models) are encouraged for scalability, but every abstraction MUST connect to `Solver.Core` via an explicit sound projection, forward simulation (`ForwardSim`), or view (`View`) theorem—or explicitly report its unbridged gap.

---

## ADR-007: Hardware Interaction Is First-Class

**Status:** Mandatory (v2.0)

- CPU privileged state (`CR*`/`MSR`/`GS_BASE`/`RFLAGS.IF` + `sti` interrupt shadow), interrupt controller delivery (`irqRaise` separated from `irqDeliver`), MMIO/PIO/posted bus writes, autonomous Device DMA & IOMMU (`VA -> PA <- IOVA`), MMU/page tables/TLB shootdown, and parameterized concurrent memory models belong directly in the machine semantics (`Solver.Machine.*`), parameterized by declarative hardware/device packs.
- Unmodeled hardware or concurrency behaviors MUST remain explicit assumptions or open gaps, never silently defined away (e.g., modeling virtual memory as direct page-table reads without TLB, or equating `cli` with a software preemption counter).

---

## ADR-008: Contracts Require Implementation Refinement

**Status:** Mandatory (v2.0)

- Declarative software contracts in `.toml` packs are **NOT** discharged merely because a callee passed unrelated local checks. Eliminating an assumed software contract requires a concrete `ContractSatisfied` / implementation-refinement proof matching the exact contract relied upon by callers (including object identity, aliasing, and interference).
- External device specifications (`DeviceSpec`) carry an explicit, separate `AssumptionKind.deviceSpec` trust boundary unless refined against a verified hardware model.

---

## ADR-009: Certificates Compose Semantically

**Status:** Mandatory (v2.0)

- End-to-end verification MUST be established through Lean semantic composition theorems (`View.product`, `View.frame_lift`, `ForwardSim.comp`, `semantic_certificate_compose`) over the same execution semantics—NEVER by presenting a boolean conjunction of disconnected checker outputs as machine-level safety.
- Every undischarged dependency MUST appear directly in the Lean theorem premises (`AllAssumptionsHold residual`), not solely in auxiliary CI JSON logs.

---

## ADR-010: Coverage Is Property-Relative

**Status:** Mandatory (v2.0)

- Reports MUST separately account for: (1) `Extracted` (syntax/layout extraction), (2) `LocallyCertified` (isolated local certificate replay), (3) `ConditionallyMachineVerified` (connected to `Solver.Core` under explicit residual assumptions), and (4) `ClosedForProperty` (transitive obligations discharged for a named property and exact build artifact).
- `PrivAsmTCB` MUST separate control-flow/artifact lifting debt, ISA contract debt, missing privilege/interrupt/device semantics, and missing binary binding—never collapsing unsupported instructions into an irreducible hardware floor.

---

## ADR-011: Rename to `Leancc`, Complete Bootable Kernel Scope & Scalable Core Verification Kernel

**Status:** Mandatory (2026-12-31)

- **Name & Compatibility**: The repository and project name is **`Leancc`** (`eunomia-bpf/leancc`, renamed from `eunomia-bpf/klean`). Backward-compatible Lean module exports (`Klean.*`) and existing CLI aliases remain intact so downstream consumers do not break.
- **No Ad Hoc Shortcuts, No Unrequested Additions**: Implement complete, general automated verification mechanisms; do not downsize the primary goal to ad-hoc per-driver or per-function shortcuts, and do not add unrequested constraints or claims beyond recorded requirements (`docs/REQUIREMENTS_ALLOWLIST.md`).
- **Two Mutually Reinforcing Goals**:
  1. **Entire Bootable Unmodified Linux Kernel** (arbitrary configs, starting from minimal bootable `vmlinux`/`bzImage`), kept under `usecases/linux/` inside `eunomia-bpf/leancc` for now (decoupled from `extractor/` and `solver/` so a future split remains zero-refactoring).
  2. **Massively Scalable Core Verification Kernel**: an automated modeling and proving engine for OS behavior, hardware behavior, C/C++, and LLVM-compiled code, capable of scaling broadly across codebases and future self-bootstrapping.
- **Patches (`patches/`)**: Multiple confirmed upstream bug fixes are maintained as independent standard unified diffs under `patches/<target>/<NNN>-<slug>.patch` without modifying read-only upstream checkouts.
- **CI-First Code-Change Resilience (Zero Proof Rewrites)**: Downstream repositories (including ubpf and usecases/linux) MUST delete manual per-function/per-opcode proof walls and rely on automated CI replay over Leancc's generic extractor and solvers (Solver.Llvm symbolic evaluation + parametric Solver.Isa.JitRefinement), so subsequent C/C++ code changes re-verify automatically without rewriting proofs.

---

## ADR-012: Permissive-License Proof Library Reuse & Open-Source Governance

**Status:** Mandatory (2027-01-01)

- **Direct Vendoring Allowed for MIT-Compatible Permissive Licenses**: Audited, zero-Mathlib, Lean `v4.35.0`-clean proof foundations licensed under **MIT, BSD-2-Clause, BSD-3-Clause, or ISC** may be vendored directly under `solver/Solver/ThirdParty/<Name>/` to avoid reinventing settled formalization work. Apache-2.0, MIT, BSD, and ISC proof libraries may instead be used as external pinned Lake dependencies via `[[require]]` in `lakefile.toml`; LGPL-2.1-or-later is allowed only as a clearly documented separate pinned Lake dependency (`proofcert`).
- **License Hygiene Is Mandatory**: Every vendored file MUST preserve the upstream copyright notice and `SPDX-License-Identifier` header plus upstream repository URL and commit SHA, and MUST be documented in `NOTICE` and `THIRD_PARTY_NOTICES.md`. Copyleft (GPL/AGPL) and non-commercial proof libraries MUST NOT be copied into `solver/`.
- **Soundness Gate Applies Equally**: Vendored modules MUST pass `scripts/check_generic_only.py` and `.klean/AxiomCheck.lean` (zero `sorry`, zero `admit`, zero `bv_decide`, zero `partial def`, standard axioms `{propext, Classical.choice, Quot.sound}` only).
- **Community Contribution Terms**: Contributions to `eunomia-bpf/leancc` are licensed under the MIT License (inbound = outbound; `CONTRIBUTING.md`), backed by clear repository engineering rules (`AGENTS.md`) and accurate READMEs.

---

## ADR-013: Parameterized Execution Environment, Pre-Compiled Primitives & Layered Trust Stack

**Status:** Mandatory (2027-01-01)

- **Execution Environment Modeling**: End-to-end verification MUST explicitly model the target's execution environment—for bare-metal/Linux kernels, the hardware platform (ISA, weak memory ordering, MMU/TLB, interrupt controllers & timers, MMIO/PIO, DMA/IOMMU, boot/reset hand-off, standard device classes) parameterized declaratively via `EnvSpec/Hardware.lean` without board/driver hardcoding in `solver/`; for user-space tools, OS syscall/POSIX/ELF contracts.
- **Pre-Compiled Verified Primitives & Compositional Reduction**: Reusable semantics, logics, ISA instruction families, concurrency/data-structure building blocks, and lower-layer library contracts MUST be proved once and pre-compiled into `.olean` libraries and content-addressed summaries, so upper-layer targets reduce automatically to compositions of already-verified primitives and modules.
- **Four-Layer Verified Trust Stack**: `Hardware Execution Environment (Layer 0)` → `Complete Bootable Linux Kernel (Layer 1)` → `Verified Standard libc such as musl (Layer 2)` → `Arbitrarily Many End-to-End Verified User-Space C/C++/JIT Tools & Self-Bootstrapping Systems (Layer 3)`.
- **Headline Demonstrations & Focus**: Primary project demonstrations focus strictly on (1) **Complete Bootable Unmodified Linux + End-to-End Verified Execution** (with `libc` and hardware execution environment) and (2) **Self-Bootstrapping & Mathematically-Gated Autonomy** (self-verification plus certificate-gated autonomous evolution).

---

## ADR-014: SSA-First Unbounded Verification & Thin Binary TV TCB Compression

**Status:** Mandatory (2027-01-02)

- **SSA-First Core Verification**: Core algorithmic verification — `MustReach`, `FrameContract`, `HeapInvariant` / `ListRep` / `TreeRep`, `ModuleCert`, `FieldContract`, `CounterSchedule`, and `PatchEquiv` — runs primarily on architecture-independent LLVM SSA IR, where data-structure, control-flow, and contract reasoning is generic across targets and ISAs.
- **Thin Binary TV Bridge**: The linked-binary layer serves strictly as a thin, generic trusted-computing-base (TCB)-compression bridge — `Translation`, `CutpointTV.Universal.transfer`, and residual inline-assembly discharge — connecting SSA-level proofs to linked artifacts. It does not duplicate program analysis in machine code: binary checkers consume SSA-derived cutpoints and transfer obligations across the SSA-to-binary boundary instead of re-deriving algorithmic properties per instruction stream.
- **Unbounded-Proof-Only Standard**: Only unbounded `∀` proofs checked by the Lean 4 kernel count as verification completion. Heuristic search, SMT/CHC proposers, and bounded or fixed-input concrete replays are untrusted speedups or concrete execution witnesses only: they may suggest candidates or produce witnesses, but they never replace unbounded kernel proofs and never count as unbounded completion.

---

## ADR-015: Upstream-First Integration & Zero-Regex Policy

**Status:** Mandatory (2027-01-02) (enforced by CI via `scripts/check_generic_only.py`)

- **Upstream-First Integration**: Never reinvent parsers, decoders, SMT solvers, or standard IR semantics when MIT, BSD, ISC, or Apache-2.0 upstream libraries exist. Reuse the upstream stack: the `llvm-19-dev` C++ IR API (and `opencompl/lean-mlir` for MLIR), `pyelftools` for ELF, `capstone` for assembly decoding, `z3-solver` only as an untrusted proposer whose outputs are re-proved in Lean, `x86lean` and `LNSym` for ISA semantics, and `Iris-Lean` / `eDieSeL` for separation-logic and weak-memory foundations (see ADR-012 for licensing and provenance rules).
- **Zero-Regex Policy**: Regular expressions (`import re`) are prohibited for parsing LLVM IR, C, ELF, assembly, DWARF, or Lean source in `extractor/` and `solver/`. The anti-regex ratchet `check_no_new_regex()` in `scripts/check_generic_only.py` hard-fails on any new `re` import under those trees and on any legacy file whose `re.*` call-site count exceeds its recorded baseline, driving every legacy file down to 0 with upstream parsers and structured JSON/AST inputs.

---

## ADR-016: Pinned LLVM Fork Submodule at `toolchain/llvm-project`

**Status:** Mandatory (2027-01-02) (enforced by CI via `scripts/check_generic_only.py`)

- **One pinned LLVM, atomically locked**: `toolchain/llvm-project` is a Git submodule pinning the dedicated fork `https://github.com/eunomia-bpf/llvm-project.git`, branch `main`, at commit `c241e3801682a3e6efbdb664dd446c6e369ebc62` (upstream `main` tip, 2027-01-02). The same commit supplies the `clang`/`lld` that compile the Linux/musl/BusyBox targets and the `libLLVM` that extracts their SSA, so target compilation and Lean SSA extraction can never drift to different LLVM versions. The fork is licensed under Apache-2.0 with the LLVM Exception. All upstream targets — LLVM `main`, torvalds/linux `master`, musl `master`, and BusyBox `master` — are built from the latest upstream source, so compiler defects discovered through extraction and verification are live upstream defects rather than artifacts of a stale release snapshot.
- **Opt-in and shallow only**: the entry sets `shallow = true` and `update = none`, and the gitlink is registered without fetching the LLVM history. Normal worktrees and GitHub Actions CI never clone it; consumers opt in with `git submodule update --init --depth 1 --checkout toolchain/llvm-project` and build `clang` and `lld` for `X86` and `AArch64`, or reuse a shared prebuilt cache keyed by the exact submodule SHA (see `toolchain/README.md`).
- **The only permitted submodule**: `.gitmodules` contains exactly this one entry, and the gitlink stays at mode `160000` pinned to the commit above. Any other submodule, any change to the entry's path, URL, branch, or shallow/update settings, and any gitlink drift is a hard CI failure. No other external Git submodule may be added.
- **Zero-TCB lowering hints and bug reproduction**: because the compiler source is pinned and reproducible, lowering hints it produces are untrusted suggestions re-checked against Lean kernel proofs, and upstream LLVM compiler bugs can be reproduced and patched against the exact source that produced the artifact under verification.
