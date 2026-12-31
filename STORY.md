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
2. **Generic, Sound-Once Solvers (`solver/` · `klean-solve`)**: Encodes reusable formal semantics, multi-resource path-sensitive interprocedural Flow solving, kernel-sound LLVM abstract interpretation & bounded termination, relational equivalence, parameterized arbitrary-N lifecycle protocols, real hardware ISA discharge (`x86lean` / `LNSym`), and automated `grind`/`omega` WP tactics—zero Linux-only hardcoding inside engine passes.
3. **Honest CI-First Zero-Trust Replay**: Every discharged certificate is replayed by Lean `v4.35.0` (zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`, zero `partial def`) and audited by `AxiomGate`. Any kernel function the generic solver cannot yet discharge stays honestly tracked as an open solver gap—driving upgrades to `solver/` that lift whole-kernel coverage and automatically benefit every other C project.

---

## 3. Six Generic Semantic Guarantees Across the Kernel (and Any Unmodified C Codebase)

| Generic Guarantee | What `klean` Models and Proves | Generic Solver (`solver/`) |
| --- | --- | --- |
| **1. Resource & Context Flow Safety** | Balanced locks (`spin_lock`/`raw_spin_lock`/`mutex`), RCU, refcounts, and allocations across all CFG paths; no `sleep-in-atomic`; automatic adaptation across `.config` matrices (`PREEMPT_RT`, `SMP`, `UP`) | `Solver.Flow` + `EnvSpec.FlowScan` + `solver/flow/` (multi-resource, path-sensitive `trylock`/`IS_ERR`, interprocedural summaries) |
| **2. Memory Bounds, Null Safety & Initialization** | Non-null, in-bounds pointer/struct/buffer accesses; no uninitialized stack reads leaking kernel memory | `Solver.Llvm.Memory` (byte-level init) + `Solver.Llvm.Abstract` (`Interval` + `KnownBits` + `PtrBounds`) |
| **3. Arithmetic & Shift UB-Freedom** | No `nsw`/`nuw` overflow traps, no division by zero or `INT_MIN / -1`, no shift >= bit-width on any input | `Solver.Llvm.Semantics` + `Solver.Llvm.Abstract` (single kernel-checked `abstract_interp_sound`) |
| **4. Bounded Termination on Callback / IRQ Paths** | Loops on interrupt, timer, hook, and bounded helper paths carry a verified strictly decreasing rank / upper bound and cannot hang a CPU | `Solver.Llvm.Termination` (generic loop-bound & rank verifier) |
| **5. Parameterized Lifecycle & Concurrency Safety** | Arbitrary-N thread/callback interleavings preserve teardown order and callback drain, preventing UAF and dangling hooks | `Solver.Lifecycle.Protocol` (generic declarative arbitrary-N protocol checker) |
| **6. Hardware ISA Discharge & Patch Equivalence** | Inline assembly (`%gs:`, `LOCK`, bitops) and JIT machine code discharged against real hardware ISA specs (`x86lean` / `LNSym`); patched `new.ll` semantically refines `old.ll` without UB or resource regressions | `Solver.Isa` (`x86lean`/`LNSym`) + `Solver.Llvm.Equiv` + `Solver.Tactics` (`grind`/`omega`) |

### Explicit Trust-Base Boundaries (Honest Scope)
- **External Callee Primitives**: Unverified external symbols declared in `.toml` packs remain explicit auditable assumptions until their own implementations are discharged.
- **Hardware Bus / DMA**: Software IR verification does not model physical device DMA writes (relies on IOMMU isolation where applicable).
- **Weak Memory Data Races**: Control-plane protocol checking covers sequential/synchronized lock and RCU interleavings; relaxed-atomic store-buffer reordering is outside the v1.2 scope.

---

## 4. Positioning Against Existing Systems

| System | Unmodified C? | Whole Linux IR + Inline ASM? | Machine-Checked Proof? | Scaling Mechanism | Exact Boundary vs `klean` |
| --- | :---: | :---: | :---: | --- | --- |
| **CompCert / ProofCert** | Partial (standard C) | No (single-threaded C) | Yes (Coq / Lean 4) | Per-function proofs | `klean` builds directly on ProofCert `CsemDirect` and adds Clang LLVM IR generic solvers, ISA discharge, termination, and concurrency protocols |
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
   - Applying `klean`'s 6 generic guarantees to ordinary out-of-tree C kernel modules (`Kbuild` + `LLVM=1`)—delivering load-time safety proofs beyond identity-only `CONFIG_MODULE_SIG`, without eBPF's language/512B-stack limits, without Rust rewrites, and without adding an unverified ~25K-line in-kernel C verifier.
3. **Proof-Carrying Livepatch (`old.ll` vs `new.ll`)**:
   - Mechanically checking dual-world `KLP_TRANSITION` resource compatibility and relational non-regression / UB-freedom between old and patched kernel functions.
4. **General C & Hardware-ISA Ecosystem Validation (`iovisor/ubpf` + User-Space C Libraries)**:
   - Demonstrating that `extractor/` + `solver/` are genuinely general—not ad-hoc Linux scripts—by verifying unmodified `iovisor/ubpf` (`vm/*.c` untouched) x86-64/ARM64 JIT encodings against `x86lean` / `LNSym` <-> `bpflean` and standalone POSIX/ringbuffer/queue C libraries (`examples/`).
