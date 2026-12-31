# Story & Vision (`STORY.md`)

**Status:** Frozen v1.1 (2026-12-31)
**Companion Documents:** [DESIGN.md](DESIGN.md) (frozen technical specification) · [DECISIONS.md](DECISIONS.md) (mandatory architectural rules)

---

## 1. The Problem: Why Systems Code Must Choose Between Unsafe C and Restricted eBPF

Real-world systems software—the Linux kernel, out-of-tree `.ko` modules, livepatches, eBPF runtimes/JITs, and POSIX C libraries—evolves continuously in **unmodified C with inline assembly and build-time `.config` matrices**. Today, engineers face an artificial dilemma:

- **eBPF** delivers load-time safety verification, **but** imposes severe language and runtime limits (512-byte stack, restricted C subset, fixed hook points, no general drivers or filesystems) **and** relies on a ~25,000-line unverified in-kernel C verifier that is itself a recurring source of privilege-escalation CVEs.
- **Unmodified Linux `.ko` kernel modules and C codebases** offer full C expressiveness, full kernel APIs, and zero runtime overhead, **but** have zero load-time safety proof: existing module signing (`CONFIG_MODULE_SIG`) proves *who built the binary*, not *whether it will deadlock, leak memory, trigger UB, infinite-loop in an interrupt handler, or cause UAF on `rmmod`*.
- **Traditional formal verification** hits two adoption walls: the **rewrite tax** (rewriting C into Rust/Verus/Aeneas or annotating every header for Frama-C/CN) and the **hand-written proof collapse** (bespoke per-module Lean state machines and 200-line manual WP proofs per function shatter on every upstream refactor).

---

## 2. The `klean` Thesis: eBPF-Grade Safety for Unmodified `.ko` Modules and General C

`klean` eliminates that dilemma with a single architectural bet:

> **Deliver eBPF-grade (and stronger) load-time safety guarantees for unmodified C kernel modules (`.ko`), livepatches, JITs, and user-space C libraries—via zero-intrusion extraction (`extractor/`) + reusable, sound-once generic solvers (`solver/`) checked by Lean 4's kernel under three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), with ZERO hand-written per-target models and ZERO in-kernel C verifier.**

### Six eBPF-Grade Semantic Guarantees for Unmodified `.ko` Modules & General C

| Safety Guarantee (eBPF Verifier Equivalent) | What `klean` Proves for Unmodified `.ko` / C | Generic Solver Backing It (`solver/`) |
| --- | --- | --- |
| **1. Lock / Refcount / RCU Balance & No Sleep-in-Atomic** | `spin_lock`/`raw_spin_lock`/`mutex`/`rcu_read_lock`/`kref`/`kmalloc`/`kfree` paired on all paths; no blocking calls under locks/IRQ; automatic `PREEMPT_RT` lock-hierarchy adaptation | `Solver.Flow` + `EnvSpec.FlowScan` + `solver/flow/` (multi-resource, path-sensitive `trylock`/`IS_ERR`, interprocedural summaries) |
| **2. Memory Bounds, Null Safety & Stack Initialization** | Pointer dereferences non-null and in-bounds; buffer/struct accesses safe; no uninitialized stack reads leaking kernel data | `Solver.Llvm.Memory` (byte-level init) + `Solver.Llvm.Abstract` (`Interval` + `KnownBits` + `PtrBounds`) |
| **3. Arithmetic & Shift UB-Freedom** | No `nsw`/`nuw` signed/unsigned overflow traps, no division by zero or `INT_MIN / -1`, no shift >= bit-width on any input | `Solver.Llvm.Semantics` + `Solver.Llvm.Abstract` (single kernel-checked `abstract_interp_sound`) |
| **4. Bounded Termination on Callback / IRQ Paths** | Loops on interrupt, timer, hook, and callback paths carry a verified upper bound / strictly decreasing rank so a module cannot hang a CPU | `Solver.Llvm.Termination` (generic loop-bound & rank verifier) |
| **5. Safe Lifecycle, Symmetric Teardown & No-UAF** | `module_init` failure paths unwind symmetrically; `module_exit` (`rmmod`) unregisters hooks and drains callbacks (`del_timer_sync`/`synchronize_rcu`) before `kfree` under arbitrary-N thread interleaving | `Solver.Lifecycle.Protocol` (generic declarative arbitrary-N protocol checker) |
| **6. Controlled Inline Assembly, JIT Refinement & Patch Non-Regression** | Inline assembly and JIT machine code discharged against real hardware ISA specs (`x86lean` / `LNSym`); livepatch/refactor `new.ll` semantically refines `old.ll` without introducing UB or resource regressions | `Solver.Isa` (`x86lean`/`LNSym`) + `Solver.Llvm.Equiv` + `Solver.Tactics` (`grind`/`omega`) |

### Explicit Trust-Base Boundaries (Honest Scope)
- **Hardware DMA**: Software IR verification cannot constrain arbitrary physical bus writes by hardware DMA engines (relies on hardware IOMMU isolation).
- **Callee Kernel Primitives**: External kernel helper contracts in declarative `.toml` packs are explicit auditable assumptions (which `klean` can also progressively discharge by verifying the kernel's own implementation of those helpers).
- **Weak Memory Data Races**: Control-plane protocol checking covers sequential/synchronized lock and RCU interleavings; relaxed-atomic hardware store-buffer reordering is outside the v1.1 scope.

---

## 3. Positioning Against Existing Systems

| System | Unmodified C? | Full Linux IR + Inline ASM? | Machine-Checked Proof? | Scaling Mechanism | Exact Boundary vs `klean` |
| --- | :---: | :---: | :---: | --- | --- |
| **eBPF Verifier** | No (restricted C + 512B stack) | No (BPF bytecode only) | No (~25K-line unverified C TCB) | Abstract interpretation in kernel | `klean` brings eBPF-grade safety to full unmodified `.ko`/C with zero runtime overhead and a minimal Lean 4 kernel TCB |
| **CompCert / ProofCert** | Partial (standard C) | No (single-threaded C) | Yes (Coq / Lean 4) | Per-function proofs | `klean` builds directly on ProofCert `CsemDirect` and adds Clang LLVM IR generic solvers, ISA discharge, termination, and concurrency protocols |
| **Verus / Aeneas** | No (Rust rewrite) | No | Yes (SMT / Lean 4) | SMT / functional translation | Targets Rust; `klean` targets existing unmodified C + inline assembly |
| **Frama-C / RefinedC / CN** | Needs source annotations | No (intrusive specs) | Partial / Coq / SMT | Inline C specs | Requires modifying C headers/sources; `klean` is strictly zero-intrusion via external declarative `.toml` packs |
| **Kani / CBMC** | Yes | Bounded loops, no kernel proofs | No (untrusted SAT/SMT) | Bounded model checking | Great for falsification; `klean` emits kernel-checked Lean 4 certificates + unbounded CFG/protocol invariants |
| **Smatch / Coccinelle** | Yes | Yes | No (heuristic) | Pattern matching / dataflow | `klean` brings zero-intrusion Linux-scale dataflow into Lean 4's verified kernel with explicit provenance |

---

## 4. Flagship End-to-End Demonstrations

`klean` proves domain-agnostic generality across four unmodified real-world targets (zero `.lean` files under `usecases/`):

1. **Proof-Carrying Linux `.ko` Modules & Whole-Kernel / `PREEMPT_RT` Safety**:
   - Real mainline Linux 7.4.0+ (`818` TUs / `16,979` functions extracted at `100.0%` with `0` unknown IR ops) and out-of-tree `.ko` modules verified purely from declarative `.toml` packs across 7 Kconfig profiles (`minimal-boot`, `UP`, `SMP`, `PREEMPT_RT`, `BPF`, `no-bpf`, `fs-mm-debug`).
2. **Proof-Carrying Livepatch (`old.ll` vs `new.ll`) & Whole-Kernel `kfunc` (`BTF_ID_FLAGS`)**:
   - Automatic relational non-regression and `KLP_TRANSITION` safety between old and patched kernel functions, plus whole-kernel verification of `KF_SLEEPABLE`/`KF_ACQUIRE`/`KF_RELEASE`/`KF_RCU` contracts.
3. **Real Hardware-ISA JIT & Inline-Assembly Verification (`iovisor/ubpf` + Linux `%gs:`/`LOCK` asm)**:
   - Downstream `require klean` verifying unmodified `iovisor/ubpf` (`vm/*.c` untouched) x86-64 and ARM64 JIT encodings against `x86lean` / `LNSym` <-> `bpflean`, plus Linux inline-assembly discharge.
4. **General Unmodified User-Space C Libraries**:
   - Standalone POSIX / ring-buffer / queue / parser C libraries (`examples/multi`, `examples/ring`, `examples/flow`, `examples/asm`) verified zero-intrusion in CI with the exact same `klean-extract` + `klean-solve` commands.
