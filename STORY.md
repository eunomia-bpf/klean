# Story & Vision (`STORY.md`)

**Status:** Frozen v1.2 (2026-12-31)
**Companion Documents:** [DESIGN.md](DESIGN.md) (frozen technical specification) · [DECISIONS.md](DECISIONS.md) (mandatory architectural rules)

---

## 1. Primary Thesis: Formally Modeling and Verifying the Entire Linux Kernel

The north-star mission of `klean` is **formally modeling and verifying the entire unmodified Linux kernel**—across real mainline builds (`LLVM=1`), arbitrary `.config` profiles (`minimal-boot`, `UP`, `SMP`, `PREEMPT_RT`, `BPF`, `fs/mm/sched/locking`), and real inline assembly—with every proof artifact checked inside the **Lean 4 kernel** under three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Realizing whole-kernel verification on a living, tens-of-millions-of-lines C kernel fails under traditional approaches for three reasons:

1. **The Rewrite & Annotation Tax**: Rewriting the Linux kernel in Rust or a proof-oriented DSL (Verus, Aeneas) or annotating every kernel header (Frama-C, RefinedC, CN) cannot cover the existing unmodified kernel.
2. **The Hand-Written Proof Collapse**: Hand-writing per-module state machines, hand-copying CFG block indices, or unfolding 200-line manual WP proofs per function cannot scale to 16,979+ compiled functions—and breaks on every kernel release or `.config` change.
3. **The Unverified Black-Box Gap**: Heuristic scanners (Smatch, Coccinelle, Coverity) scale to Linux, but produce no machine-checkable proof artifact and provide no formal soundness guarantee.

---

## 2. How `klean` Scales to Whole-Kernel Linux: Generic Extractor + Sound-Once Generic Solvers

Because hand-crafted per-subsystem proofs can never scale to the entire Linux kernel, `klean` separates **zero-intrusion extraction** from **general, sound-once modeling and solvers**:

> **Build a strictly domain-agnostic `extractor/` (`klean-extract`) and `solver/` (`klean-solve`) whose soundness is proved ONCE in Lean 4, parameterized purely by declarative `.toml` rule packs—with ZERO hand-written per-target models under `usecases/` and ZERO checked-in generated AST dumps.**

1. **Zero-Intrusion Front End (`extractor/` · `klean-extract`)**: Streams unmodified C directly from `compile_commands.json` / Kbuild `LLVM=1` (Clang LLVM IR SSA/CFG/DWARF/inline-assembly and ProofCert `Csyntax`), already extracting **100.0% (16,979 / 16,979 functions across 818 TUs, 0 unknown ops)** of bootable mainline Linux 7.4.0+ (`f69035c81`).
2. **Generic, Sound-Once Solvers (`solver/` · `klean-solve`)**: Encodes reusable formal semantics, multi-resource path-sensitive interprocedural Flow & dominance solving, kernel-sound LLVM abstract interpretation & bounded termination, relational equivalence, parameterized arbitrary-N lifecycle protocols, real hardware ISA discharge (`x86lean` / `LNSym`), and automated `grind`/`omega` WP tactics—zero Linux-only hardcoding inside engine passes.
3. **Closed-Loop Discovery & Verified Fixes (`patches/`)**: When `klean` uncovers a confirmed real bug in unmodified upstream C or Linux code, the upstream source stays untouched; the candidate fix lives as a clean unified diff under `patches/` alongside its reproducible `klean-extract` + `klean-solve` before/after verification (proving the bug is fixed and introduces no regression).
4. **Honest CI-First Zero-Trust Replay**: Every discharged certificate is replayed by Lean `v4.35.0` (zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`, zero `partial def`) and audited by `AxiomGate`. Any kernel function the generic solver cannot yet discharge stays honestly tracked as an open solver gap—driving upgrades to `solver/` that lift whole-kernel coverage and automatically benefit every other C project.

---

## 3. Extensible Generic Semantic Guarantees (No Artificial Ceiling)

Rather than capping verification at a narrow checklist, `klean`'s generic solver engines are designed to discharge **as many whole-kernel and general-C semantic safety classes as can be expressed declaratively and proved sound once in Lean 4**. The v1.2 baseline catalog covers **11 concrete, solver-decidable property classes**—and expands purely by adding declarative pack rules or reusable solver domains:

| # | Generic Semantic Guarantee | What `klean` Models and Proves Across Linux & General C | Powered By (`solver/`) |
| --- | --- | --- | --- |
| **1** | **Resource Balance & No Sleep-in-Atomic** | Locks (`spin_lock`/`raw_spin_lock`/`mutex`), RCU, refcounts, allocations, and descriptors balanced on all paths; no blocking in atomic/locked contexts; automatic `.config` (`PREEMPT_RT`/`SMP`/`UP`) adaptation | `Solver.Flow` + `EnvSpec.FlowScan` |
| **2** | **Static Lock-Order / Deadlock Freedom** | Whole-callgraph lock-hierarchy DAG acyclicity (static, all-path, Lean-checked `lockdep` preventing AB-BA deadlocks without needing runtime hit) | `Solver.Flow` (interprocedural lock graph) |
| **3** | **Memory Bounds, Null Safety & Stack-Init / Infoleak Freedom** | Non-null, in-bounds pointer/struct/buffer accesses; no uninitialized stack reads or uninitialized struct padding leaking to user space (`copy_to_user`) | `Solver.Llvm.Memory` + `Solver.Llvm.Abstract` |
| **4** | **Three-State Pointer (`Null`/`ErrPtr`/`ValidPtr`) & Typestate Safety** | Distinguishes `NULL`, `ERR_PTR(-errno)`, and valid pointers—catching missing `IS_ERR()` checks and out-of-order object lifecycle calls | `Solver.Flow` (path-sensitive) + `Solver.Llvm.Abstract` |
| **5** | **Arithmetic & Shift UB-Freedom** | No `nsw`/`nuw` overflow traps, no division by zero or `INT_MIN / -1`, no shift >= bit-width on any input | `Solver.Llvm.Semantics` + `Solver.Llvm.Abstract` |
| **6** | **User/Kernel Taint & Boundary Safety (`__user`)** | No direct dereference of `__user` (`addrspace(1)`) pointers without `copy_from_user`/`get_user`; untrusted user lengths/indices sanitized before indexing or allocation | `Solver.Llvm.Abstract` + `Solver.Flow` |
| **7** | **Capability & Security-Check Dominance** | Every CFG entry path reaching a sensitive/privileged operation is dominated by the required authorization check (`capable`/`ns_capable`/`security_*`), ruling out bypass paths | `Solver.Flow` (CFG dominance / `requires` guards) |
| **8** | **Bounded Kernel Stack Usage** | Provable worst-case stack-frame upper bound across static call graphs (`alloca` sizes along call DAG <= kernel stack limit), preventing kernel stack overflow | `extractor/llvm` + `Solver.Flow` / `Llvm` |
| **9** | **Bounded Termination on Callback / IRQ Paths** | Loops on interrupt, timer, hook, and bounded helper paths carry a verified strictly decreasing rank / upper bound and cannot hang a CPU | `Solver.Llvm.Termination` |
| **10** | **Parameterized Lifecycle & Concurrency Safety (No UAF)** | Arbitrary-N thread/callback interleavings preserve teardown order and callback drain (`del_timer_sync`/`synchronize_rcu`), preventing UAF and dangling hooks | `Solver.Lifecycle.Protocol` |
| **11** | **Hardware ISA Discharge & Relational Patch Equivalence** | Inline assembly (`%gs:`, `LOCK`, bitops) and JIT machine code discharged against real hardware ISA specs (`x86lean`/`LNSym`); patched `new.ll` refines `old.ll` without UB or resource regressions | `Solver.Isa` + `Solver.Llvm.Equiv` + `Solver.Tactics` |

### Explicit Trust-Base Boundaries (Honest Scope)
- **External Callee Primitives**: Unverified external symbols declared in `.toml` packs remain explicit auditable assumptions until their own implementations are discharged.
- **Hardware Bus / DMA**: Software IR verification does not model physical device DMA writes (relies on IOMMU isolation where applicable).
- **Weak Memory Data Races**: Control-plane protocol checking covers sequential/synchronized lock and RCU interleavings; relaxed-atomic store-buffer reordering is outside the v1.2 scope (extensible in future memory-model layers).

---

## 4. Positioning Against Existing Systems

| System | Unmodified C? | Whole Linux IR + Inline ASM? | Machine-Checked Proof? | Scaling Mechanism | Exact Boundary vs `klean` |
| --- | :---: | :---: | :---: | --- | --- |
| **CompCert / ProofCert** | Partial (standard C) | No (single-threaded C) | Yes (Coq / Lean 4) | Per-function proofs | `klean` builds directly on ProofCert `CsemDirect` and adds Clang LLVM IR generic solvers, ISA discharge, termination, dominance, and concurrency protocols |
| **Verus / Aeneas** | No (Rust rewrite) | No | Yes (SMT / Lean 4) | SMT / functional translation | Targets Rust; `klean` models and verifies existing unmodified Linux C + inline assembly |
| **Frama-C / RefinedC / CN** | Needs source annotations | No (intrusive specs) | Partial / Coq / SMT | Inline C specs | Requires modifying C headers/sources; `klean` is strictly zero-intrusion via external declarative `.toml` packs |
| **Kani / CBMC** | Yes | Bounded loops, no kernel proofs | No (untrusted SAT/SMT) | Bounded model checking | Great for falsification; `klean` emits kernel-checked Lean 4 certificates + unbounded CFG/protocol invariants |
| **Smatch / Coccinelle** | Yes | Yes | No (heuristic) | Pattern matching / dataflow | `klean` brings zero-intrusion Linux-scale dataflow into Lean 4's verified kernel with explicit provenance |

---

## 5. Use Cases Enabled by Whole-Kernel Modeling & the Generic Engine

All use cases live strictly as **declarative consumers** (zero hand-written `.lean` files under `usecases/`):

1. **Whole-Kernel Subsystems, `kfunc` (`BTF_ID_FLAGS`) & Cross-`.config` (`PREEMPT_RT`) (`usecases/linux/`)**:
   - Scaling zero-handwriting verification across mainline Linux 7.4+ (`seccomp`, `futex`, `mm/slub`, `fs/proc`, `kernel/sched`, `kernel/locking`, BPF runtime TCB), verifying `BTF_ID_FLAGS` (`KF_SLEEPABLE`/`KF_ACQUIRE`/`KF_RELEASE`/`KF_RCU`) contracts, and checking lock/IRQ invariance across 7 Kconfig profiles including `PREEMPT_RT`.
2. **Proof-Carrying `.ko` Kernel Modules (eBPF-Grade Safety for Unmodified `.ko`)**:
   - Applying `klean`'s generic guarantees to ordinary out-of-tree C kernel modules (`Kbuild` + `LLVM=1`)—delivering load-time safety proofs beyond identity-only `CONFIG_MODULE_SIG`, without eBPF's language/512B-stack limits, without Rust rewrites, and without adding an unverified ~25K-line in-kernel C verifier.
3. **Proof-Carrying Livepatch (`old.ll` vs `new.ll`)**:
   - Mechanically checking dual-world `KLP_TRANSITION` resource compatibility and relational non-regression / UB-freedom between old and patched kernel functions.
4. **General C & Hardware-ISA Ecosystem Validation (`iovisor/ubpf` + User-Space C Libraries)**:
   - Demonstrating that `extractor/` + `solver/` are genuinely general—not ad-hoc Linux scripts—by verifying unmodified `iovisor/ubpf` (`vm/*.c` untouched) x86-64/ARM64 JIT encodings against `x86lean` / `LNSym` <-> `bpflean` and standalone POSIX/ringbuffer/queue C libraries (`examples/`).
