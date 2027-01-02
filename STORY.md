# Story & Vision (`STORY.md`)

**Status:** Frozen v2.1 (2027-01-01)
**Companion Documents:** [DESIGN.md](DESIGN.md) (frozen v2.1 technical specification) · [DECISIONS.md](DECISIONS.md) (ADR-001..013) · [AGENTS.md](AGENTS.md) · [CONTRIBUTING.md](CONTRIBUTING.md)

---

## 1. Primary Thesis: Complete Bootable Linux, Verified Execution Environments, and a Scalable Core Verification Kernel

The north-star mission of **Leancc** (`eunomia-bpf/leancc`, formerly `klean`) is twofold and mutually reinforcing:

1. **Formally modeling and verifying the entire bootable unmodified Linux kernel** under `usecases/linux/`—every function, inline assembly site, startup/entry `.S` assembly, linked ELF/`bzImage` artifact, concrete `.config` profile (`minimal-boot`, `UP`, `SMP`, `PREEMPT_RT`, `BPF`, `fs/mm/sched/locking`), and **first-class hardware execution environment** (CPU architectural/privileged state, weak memory ordering, MMU/TLB, interrupt controllers & timers, MMIO/PIO, DMA/IOMMU, boot/reset hand-off, and standard device classes)—with zero single-driver or single-path hacks.
2. **Building a massively scalable, domain-agnostic core verification kernel** (`extractor/` + `solver/`) and **layered Verified Trust Stack** so that once the hardware execution environment, Linux kernel, and standard `libc` (such as `musl`) are verified as pre-compiled modules and primitives, arbitrarily many downstream C/C++/JIT/system tools can be formally verified end-to-end by automatically reducing them to compositions of already-verified primitives and modules—with every proof checked inside the **Lean 4 (`v4.35.0`) kernel** under three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Traditional verification paths break down at OS and ecosystem scale for three distinct reasons:

1. **The Rewrite & Annotation Tax**: Rewriting Linux, `libc`, and user-space ecosystems in a proof-oriented language or annotating every header in-place cannot keep pace with living C/C++ and assembly codebases.
2. **The Hand-Written Proof Collapse**: Authoring per-module state machines, hand-copying CFG block indices, or unfolding hundreds of lines of manual WP scripts per function cannot scale to tens of thousands of functions and breaks on every upstream commit or `.config` rebuild.
3. **The Black-Box Environment & Fragmented-Engine Illusion**: Proving a single library while assuming the OS kernel, `libc`, and hardware as opaque axioms leaves real cross-boundary bugs (such as DMA-after-free, weak-memory reordering, or stale TLB entries) outside the proof, while disconnected checkers without a shared execution semantics fail to compose end-to-end.

---

## 2. Pre-Compiled Primitives, Compositional Reduction, and the Verified Trust Stack

Leancc achieves both mathematical unity and ecosystem scale by combining **one parameterized machine-and-environment semantics**, **pre-compiled verified primitives (`.olean`)**, **external search + Lean reflective certificate replay**, and a **four-layer Verified Trust Stack**:

```text
Layer 0 — Hardware Execution Environment & Core Primitives (verified once, pre-compiled .olean)
          Public ISA semantics (x86lean, LNSym, bpflean) + Solver.Machine (MMU/TLB, TSO/C23 weak memory,
          interrupt controllers/timers, MMIO/PIO, DMA/IOMMU, boot/reset, standard device classes)
          + Solver.ThirdParty (MIT MoverLogic rely-guarantee/reduction; Apache-2.0 EDSL C23 atomic,
          TSO, linearizability, ELF64 loader, word math, C23/C++26 source semantics & VCG; Iris CSL)
            │
            ▼  Compositional reduction + content-addressed module summaries
Layer 1 — Complete Bootable Unmodified Linux Kernel (`usecases/linux/`)
          Exports verified syscall, virtual-memory, process, file, network, and eBPF ABI contracts
            │
            ▼  Contracts discharged by kernel proofs (not opaque axioms)
Layer 2 — Verified Standard `libc` (e.g. `musl`: allocator, string/memory, stdio, pthread/atomic, sockets)
          Pre-compiled as a shared, verified primitive & summary library for the entire ecosystem
            │
            ▼  User programs reduce automatically to compositions of verified primitives & modules
Layer 3 — Arbitrarily Many End-to-End Verified Tools (`ubpf`, C/C++ libraries, coreutils, TLS/crypto,
          databases, proxies, container runtimes, and future compiler/verifier self-bootstrapping)
          CI automatically re-verifies code changes incrementally without rewriting proofs.
```

> **Architectural Core**: Maintain a strictly domain-agnostic `extractor/` (`klean-extract`) and `solver/` (`klean-solve`) centered on one parameterized `Solver.Core` execution semantics (`MachineState × Event × MachineState`), where every specialized analysis (Flow, Value/Memory, Concurrency/Protocol, Progress, Relational, ISA) connects via a kernel-checked projection, simulation, or refinement theorem, driven purely by declarative `.toml` packs—with **ZERO** hand-written `.lean` under `usecases/` or `patches/` and **ZERO** target-specific struct/symbol/driver hardcoding in `extractor/` or `solver/`.

1. **Zero-Intrusion Extraction (`extractor/` · `klean-extract`)**: Streams unmodified C/C++ directly from `compile_commands.json` / Kbuild `LLVM=1` (Clang LLVM IR SSA/CFG/DWARF/inline-assembly and ProofCert `Csyntax`), binding extracted artifacts to exact build flags and type layouts (already extracting **100.0% / 16,979 of 16,979 functions** across 818 TUs of bootable mainline Linux 7.4.0+ `f69035c81`).
2. **Parameterized Execution Environment (`solver/Solver/Core/`, `solver/Solver/Machine/`, `EnvSpec/Hardware.lean`)**: Keeps generic hardware/OS mechanisms inside `solver/` and platform/board/device specifics in declarative `EnvSpec` `.toml` packs (CPU privileged state, `sti` shadow, interrupt controllers & timers, MMIO/PIO/posted writes, DMA/IOMMU, MMU/TLB shootdown, boot/reset hand-off, and weak memory ordering `Sequential -> SC -> x86-TSO -> C23/Arch -> Device`), cross-checked via QEMU/hardware conformance testing.
3. **Pre-Compiled Verified Primitives & Automated Reduction (`solver/Solver/`)**: Proves reusable building blocks once into pre-compiled `.olean` libraries (ISA instruction families, symbolic LLVM & loop rules, resource flow, rely-guarantee & Mover Logic reduction, C23 weak memory, ELF64 loading, C23/C++26 VCG), discovers invariants/summaries externally, and replays compact certificates inside Lean with content-addressed incremental caching (`solver/flow/cache.py`).
4. **Permissive-License Reuse & Open-Source Governance**: Directly vendors compatible permissive-license Lean 4 proof foundations (Apache-2.0 / MIT / BSD / ISC) under `solver/Solver/ThirdParty/` with full copyright/SPDX headers (`NOTICE`, `THIRD_PARTY_NOTICES.md`) rather than reinventing settled theory.
5. **Closed-Loop Bug Fixes (`patches/`)**: Confirmed upstream defects stay outside read-only source checkouts as clean unified diffs under `patches/<target>/<NNN>-<slug>.patch` paired with reproducible before/after verification commands.

---

## 3. Property-Relative Verification Scope & Honest Trust Boundaries

Following **ADR-010**, every verification report separates four evidence tiers for a named property and concrete build artifact:

1. **`Extracted`**: Syntax, CFG/SSA, DWARF layout, and inline-assembly sites extracted from the exact build database.
2. **`LocallyCertified`**: Isolated local certificate (`Flow`, `Value/Memory`, `Dispatch`, `Protocol`, `Progress`, `Relational`, `ISA`) replayed in Lean and audited by `AxiomGate`.
3. **`ConditionallyMachineVerified`**: Connected to `Solver.Core.MachineSemantics` via a checked projection/simulation/refinement theorem under an explicit, finite residual assumption list `H` appearing directly in the Lean theorem premises.
4. **`ClosedForProperty`**: Transitive callee contracts and relevant hardware/ISA obligations discharged by concrete refinement proofs, shrinking `H` monotonically to the irreducible hardware/platform/compiler assumptions.

### Property Classes Targeted Through Unified Sound Views
- **Resource, Execution-Context & Concurrency Safety**: Object-aware lock/RCU/refcount/IRQ balance, sleep-in-atomic absence, lock-order acyclicity, rely-guarantee interference preservation, and Mover Logic reduction.
- **Value, Memory & Initialization Safety**: LLVM `poison`/`freeze`-accurate arithmetic/shift UB-freedom, defined branch/switch selectors, pointer bounds/null/`ERR_PTR` safety, uninitialized stack/padding read prevention, and explicit address-space/taint boundary checks.
- **Hardware-Software, Boot & DMA Lifecycle Safety**: Boot/reset-to-ELF entry soundness, interrupt masking vs software preemption refinement, MMIO/PIO protocol compliance, DMA/IOMMU ownership and drain before free across CPU, IRQ, and device boundaries, and TLB invalidation before page reclaim.
- **Progress, Relational Livepatch & ISA Refinement**: Well-founded bounded termination under explicit fairness/environment assumptions; contextual refinement for C/C++ refactors and Livepatch transitions; real `x86lean`/`LNSym` instruction-effect refinement plus an explicit, monotonically shrinking `PrivAsmTCB` ledger.

### Explicit Trust-Base Boundaries (Always Inside Theorem Premises)
- Any undischarged software contract, external hardware/device behavioral assumption (`EnvSpec.Hardware`), compiler/linker/runtime-patching (`alternatives`/`static_keys`) translation gap, or unmodeled weak-memory/silicon assumption remains an explicit, auditable premise in the Lean theorem—never hidden inside CI logs.

---

## 4. Positioning Against Existing Systems

| System | Strengths | Key Boundary vs Leancc |
| --- | --- | --- |
| **seL4 / CertiKOS / MIT `xv6iris` (`MachCSL`)** | End-to-end implementation-to-machine refinement (including hardware/interrupts/DMA in `MachCSL`) | Requires dedicated small kernels or months of bespoke proof engineering; Leancc imports the same machine-refinement discipline while targeting **complete unmodified Linux builds** and a reusable multi-layer trust stack via pre-compiled primitives and reflective certificates. |
| **CompCert / CompCert4Lean / ProofCert** | Verified compilation and source-level C semantics | Leancc links ProofCert `CsemDirect` for source-C proofs and connects extracted LLVM/ELF/ISA artifacts into one parameterized machine semantics alongside zero-dependency C23/C++26 source VCG (`EDSL.Source`). |
| **Verus / Aeneas / RefinedC / CN** | Expressive ownership/separation specs and strong automation | Requires Rust rewrites or invasive C annotations; Leancc keeps upstream C/C++ untouched via external declarative contracts and pre-compiled verified primitives so code changes re-verify automatically in CI. |
| **Kani / CBMC / Smatch / Coccinelle** | Fast bug finding and Linux-scale engineering applicability | Leancc turns Linux-scale external search into independently replayable, artifact-bound Lean 4 certificates with explicit assumption ledgers and progressive implementation discharge. |

### 4.1 Compiler–Verifier Co-Design over Hand-Specification of a Frozen Kernel

seL4, CertiKOS, and MachCSL/xv6 demonstrate that a small, frozen, simplified kernel can be given a hand-written specification and a bespoke proof of implementation refinement, but that discipline does not transfer unchanged to a living operating system: the specification, the proof scripts, and the target all have to be rewritten whenever the kernel, its configuration, or its toolchain moves. Leancc therefore reuses only the reusable low-level foundations from that tradition — permissive-license MachCSL/Iris separation-logic primitives for hardware, MMU page tables, and interrupt and device ownership — and co-designs the rest with the compiler and the build pipeline instead of hand-specifying the operating system itself. Extraction consumes the artifacts a real build already produces (LLVM IR SSA/CFG, DWARF layout, inline-assembly sites, and the linked ELF64 image, bound to exact flags and `.config`), external search drives automated solvers over those artifacts, and the compiler backend is closed by property-directed translation validation against the checked semantics, so a proof is a function of the artifact under test and ordinary upstream changes re-verify without a parallel hand-maintained formal twin of Linux.

### 4.2 Verified Native Kernel Modules vs. Restricted In-Kernel Extensions

If an engine can automatically verify Linux safety properties — pointer and memory bounds, write exclusion and aliasing discipline, lock, preemption, and interrupt balance, and termination or step bounds — and check an arbitrary C kernel module against those properties before load, with an independently replayable machine-code certificate checked by the Lean 4 kernel rather than trusted from the producer, then safe extensibility no longer has to be bought by shrinking the extension language to a restricted bytecode subset and paying for a complex, bug-prone in-kernel verifier plus JIT, as eBPF does. The remaining case for restricted hook frameworks is operational rather than a proof-theoretic necessity: CO-RE/BTF keeps a probe portable across kernel versions and ABIs without rebuilding against each target, millisecond ad-hoc production tracing probes are valuable precisely because they need no offline extraction or solving toolchain, and a uniform hook and resource-budget contract gives multi-tenant operators a single admission and accounting discipline. Leancc treats those as complementary deployment surfaces to be served where they genuinely help, not as the ceiling on what a kernel module may safely do.

---

## 5. Declarative Use Cases & Roadmap (Zero `.lean` Under `usecases/`)

1. **Complete Bootable Unmodified Linux 7.4+ Kernel (`usecases/linux/`)**:
   - Whole-kernel sweeps across ALL functions, inline-assembly sites, `.S` entry code, linked ELF/`bzImage` artifacts, and concrete `.config` profiles (`minimal-boot`, `UP`, `SMP`, `PREEMPT_RT`, `BPF`, `kfunc`/`BTF_ID_FLAGS`)—zero single-driver shortcuts.
2. **Proof-Carrying `.ko` Kernel Modules & Livepatch (`old.ll` vs `new.ll`)**:
   - Declarative safety contracts for unmodified C `.ko` modules without eBPF's language/stack limits, without static `allowed_calls` allowlists, and without an unverified in-kernel verifier; contextual refinement and transition safety for livepatches.
3. **Standard `libc` Layer (Planned `usecases/musl/`)**:
   - Verifying a clean, unmodified standard `libc` (`musl`) on top of Linux's verified syscall ABI so allocator, string/memory, stdio, threading, and socket routines become pre-compiled verified modules reusable by all user-space tools.
4. **General C/C++ & JIT Verification (`iovisor/ubpf` + Ecosystem Tools)**:
   - Zero-manual-proof CI verification of `ubpf` x86-64/ARM64 JITs (`x86lean`/`LNSym` <-> `bpflean` + `Solver.Llvm` symbolic execution) and standalone C/C++ libraries, scaling toward verified user-space toolchains and compiler self-bootstrapping.

---

## 6. Flagship Demonstrations (Primary Focus)

Leancc focuses its public flagship milestones strictly on two end-to-end demonstrations (other use cases such as `.ko` modules, livepatch, and `ubpf` serve as general engine validation, not the headline focus):

1. **Bootable Unmodified Linux + End-to-End Verified Stack**: Boot an unmodified mainline Linux kernel (`bzImage`/`vmlinux`) together with a verified `libc` (`musl`) and real user-space execution from hardware reset through kernel syscalls and I/O—backed by a live, machine-checked Lean 4 coverage map, explicit hardware/TCB premises (`0 sorry`, standard axioms only), and reproducible QEMU/hardware execution.
2. **Self-Bootstrapping & Mathematically-Gated Autonomy**: Close the full trust loop by running Leancc on top of the verified Linux + `libc` stack to verify itself, and enabling autonomous self-evolving OS/software workflows where every automatically proposed fix or optimization must earn a kernel-checked Lean 4 certificate before live deployment or merge.
