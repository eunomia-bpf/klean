# Story & Vision (`STORY.md`)

**Status:** Frozen v2.0 (2026-12-31)
**Companion Documents:** [DESIGN.md](DESIGN.md) (frozen v2.0 technical specification) · [DECISIONS.md](DECISIONS.md) (ADR-001..011)

---

## 1. Primary Thesis: Formally Modeling and Verifying the Entire Unmodified Linux Kernel

The north-star mission of **Leancc** (formerly `klean`) is **formally modeling and verifying the entire bootable unmodified Linux kernel** while building a **massively scalable, domain-agnostic core verification kernel** for OS behavior, hardware interaction, C/C++, and LLVM-compiled code (including future self-bootstrapping)—across real mainline builds (`LLVM=1`), concrete `.config` profiles (`minimal-boot`, `UP`, `SMP`, `PREEMPT_RT`, `BPF`, `fs/mm/sched/locking`), real inline assembly, and **first-class hardware interaction mechanisms** (interrupts/IRQ, MMIO/PIO, DMA/IOMMU, MMU/page tables/TLB, privileged CPU registers, and concurrent memory ordering)—with every machine-checked proof verified inside the **Lean 4 kernel** under three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Traditional verification paths break down at Linux scale for three distinct reasons:

1. **The Rewrite & Annotation Tax**: Rewriting the kernel in a proof-oriented language or annotating every header in-place cannot cover tens of millions of lines of living C and assembly.
2. **The Hand-Written Proof Collapse**: Authoring per-module state machines, hand-copying CFG block indices, or unfolding 200-line manual WP scripts per function cannot scale to tens of thousands of kernel functions and breaks on every kernel release or `.config` rebuild.
3. **The Fragmented-Engine / Unverified-Scanner Illusion**: Heuristic static analyzers (Smatch, Coccinelle, Coverity) scale to Linux without kernel-checked proofs, while assembling multiple disconnected formal checkers (a CFG resource checker, a single-threaded IR interpreter, an isolated protocol automaton, and single-instruction ISA replay) without a shared machine semantics still permits real kernel-hardware bugs such as DMA-after-free across CPU, IRQ, and device boundaries.

---

## 2. How `klean` Achieves Both Mathematical Unity and Whole-Kernel Scale

`klean` combines **one authoritative kernel-hardware execution semantics**, **multiple proven sound projections (views)**, **external native solving**, and **Lean 4 reflective certificate composition**:

> **Build a strictly domain-agnostic `extractor/` (`klean-extract`) and `solver/` (`klean-solve`) centered on one parameterized `Solver.Core` kernel-hardware execution semantics (`MachineState × Event × MachineState`), where every specialized analysis (Flow, Value/Memory, Protocol/Ownership, Progress, Relational, ISA) connects via a kernel-checked projection, simulation, or refinement theorem, driven purely by declarative `.toml` packs—with ZERO hand-written per-target `.lean` under `usecases/` or `patches/` and ZERO target-specific struct/symbol hardcoding in `extractor/` or `solver/`.**

1. **Zero-Intrusion Extraction (`extractor/` · `klean-extract`)**: Streams unmodified C directly from `compile_commands.json` / Kbuild `LLVM=1` (Clang LLVM IR SSA/CFG/DWARF/inline-assembly and ProofCert `Csyntax`), binding extracted artifacts to exact build flags and type layouts (already extracting **100.0% / 16,979 of 16,979 functions** across 818 TUs of bootable mainline Linux 7.4.0+ `f69035c81`).
2. **One Authoritative Machine Semantics + First-Class Hardware Interaction (`solver/Solver/Core/` & `solver/Solver/Machine/`)**: Models CPU architectural/privileged state (`CR*`/`MSR`/`GS_BASE`/`RFLAGS.IF`/`sti` interrupt shadow), interrupt controller delivery (`irqRaise` separated from `irqDeliver`), autonomous device transitions (MMIO/PIO/posted writes), DMA & IOMMU (`VA -> PA <- IOVA` and device ownership), MMU/TLB shootdown, and parameterized memory ordering (`Sequential -> SC -> x86-TSO -> Arch -> Device`) under a single `Step` relation and erasable `GhostState`.
3. **Sound Views + Semantic Composition (`solver/Solver/Analysis/` & `solver/Solver/Certificate/`)**: Heavy fixpoint, alias, summary, invariant, and protocol search runs outside Lean; Lean replays compact certificates through sound-once reflective checkers, lifts local proofs into full `MachineState` safety via one-time frame/localization theorems (so pure arithmetic functions never unfold APIC/MMU/DMA), and discharges external contract assumptions **only** via `implementation_refines_contract`.
4. **Closed-Loop Bug Fixes (`patches/`)**: Confirmed upstream defects stay outside the read-only source checkout as clean unified diffs under `patches/<target>/` paired with reproducible before/after `klean-extract` + `klean-solve` verification commands.

---

## 3. Property-Relative Verification Scope & Honest Trust Boundaries

Following **ADR-010**, `klean` never conflates parsing, local checking, and whole-machine proof. Every verification report separates four explicit levels relative to a named property and concrete build artifact:

1. **`Extracted`**: Artifact parsed and bound to build flags, target ABI, and DWARF/IR layout metadata (syntax coverage, not semantic proof).
2. **`LocallyCertified`**: Function or slice passed a reflective local view certificate (`Flow`, `Value/Memory`, `Protocol`, `Progress`, `Relational`, `ISA`) replayed in Lean and audited by `AxiomGate`.
3. **`ConditionallyMachineVerified`**: Connected to `Solver.Core.MachineSemantics` via a checked projection/simulation/refinement theorem under an explicit, finite residual assumption list `H` appearing directly in the Lean theorem premises.
4. **`ClosedForProperty`**: Transitive callee contracts and relevant hardware/ISA obligations discharged by concrete refinement proofs, shrinking `H` monotonically to the irreducible platform/device/compiler assumptions.

### Property Classes Targeted Through Unified Sound Views
- **Resource, Execution-Context & Concurrency Safety**: Object-aware lock/RCU/refcount/IRQ balance, sleep-in-atomic absence, lock-order acyclicity (within covered wait/IRQ scope), and rely-guarantee interference preservation.
- **Value, Memory & Initialization Safety**: LLVM `poison`/`freeze`-accurate arithmetic/shift UB-freedom, pointer bounds/null/`ERR_PTR` safety, uninitialized stack/padding read prevention, and explicit address-space/taint boundary checks (when preserved by the concrete build).
- **Hardware-Software & DMA Lifecycle Safety**: Interrupt masking vs software preemption refinement, MMIO/PIO protocol compliance, DMA/IOMMU ownership and drain before free (`driver_no_access_after_free` across CPU, IRQ handler, and autonomous device DMA), and TLB invalidation before page reclaim.
- **Progress, Relational Livepatch & ISA Refinement**: Well-founded bounded termination under explicit fairness/environment assumptions; contextual refinement for C refactors and Livepatch transitions; real `x86lean`/`LNSym` instruction-effect refinement plus explicit privileged/control-flow debt tracking.

### Explicit Trust-Base Boundaries (Always Inside Theorem Premises)
- Any undischarged software contract, external device behavioral spec (`DeviceSpec`), compiler/linker/runtime-patching (`alternatives`/`static_keys`) translation gap, or unmodeled weak-memory/hardware layer remains an explicit, auditable premise in the theorem—never hidden inside CI JSON summaries or silenced by `AxiomGate`.

---

## 4. Positioning Against Existing Systems

| System | Strengths | Key Boundary vs `klean` |
| --- | --- | --- |
| **seL4 / CertiKOS / MIT `xv6iris` (`MachCSL`)** | End-to-end implementation-to-machine refinement (including hardware/interrupts/DMA in `MachCSL`) | Requires dedicated kernels or months of bespoke proof engineering; `klean` imports the same refinement discipline while targeting **unmodified Linux builds** through generic sound views and external-search + reflective certificates. |
| **CompCert / CompCert4Lean / ProofCert** | Verified compilation and source-level C semantics | `klean` reuses ProofCert `CsemDirect` for source-C proofs and connects extracted LLVM/ISA artifacts into one parameterized machine semantics instead of treating compiler verification as automatic source UB-freedom. |
| **Verus / Aeneas / RefinedC / CN** | Expressive ownership/separation specs and strong automation | Requires Rust rewrites or invasive C annotations; `klean` keeps upstream C untouched via external typed contracts while explicitly accounting for specification effort and trust boundaries. |
| **Kani / CBMC / Smatch / Coccinelle** | Fast bug finding and Linux-scale engineering applicability | `klean` turns Linux-scale external search into independently replayable, artifact-bound Lean 4 certificates with explicit assumption ledgers and progressive implementation discharge. |

---

## 5. Declarative Use Cases (Zero `.lean` Under `usecases/`)

1. **Whole-Kernel Linux 7.4+ Subsystems, Hardware Drivers & Cross-`.config` (`usecases/linux/`)**:
   - Vertical architecture benchmark: a real Linux driver slice uniting C/LLVM, inline ASM/IRQ masking, lock, descriptor publication, memory barrier, MMIO doorbell, autonomous Device DMA, completion IRQ, and teardown/reclamation (`driver_no_access_after_free`).
   - Whole-kernel sweeps across concrete `.config` builds (`minimal-boot`, `UP`, `SMP`, `PREEMPT_RT`, `BPF`, `kfunc`/`BTF_ID_FLAGS`).
2. **Proof-Carrying `.ko` Kernel Modules**: Declarative safety contracts for unmodified C `.ko` modules without eBPF's language/512B-stack limits, without static `allowed_calls` allowlists, and without an unverified in-kernel verifier.
3. **Proof-Carrying Livepatch (`old.ll` vs `new.ll`)**: Contextual refinement and transition-safety contracts across dual-world livepatch updates.
4. **General C & Hardware-ISA Validation (`iovisor/ubpf` + POSIX C Libraries)**: Proves `extractor/` + `solver/` carry zero kernel lock-in by discharging `ubpf` x86-64/ARM64 JIT encodings (`x86lean`/`LNSym` <-> `bpflean`) and standalone C libraries (`examples/`).
