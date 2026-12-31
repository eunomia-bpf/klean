# Story & Vision (`STORY.md`)

**Status:** Frozen v1.0 (2026-12-31)
**Companion Documents:** [DESIGN.md](DESIGN.md) (frozen technical specification) · [DECISIONS.md](DECISIONS.md) (mandatory architectural rules)

---

## 1. The Problem: Why Formal Verification Does Not Stick on Real C and Kernel Code

Real-world systems software—the Linux kernel, eBPF runtimes and JIT compilers, hypervisors, libc/POSIX libraries—evolves continuously in **unmodified C with inline assembly and build-time configuration matrices**. Existing formal verification approaches hit three structural walls when applied to living C codebases:

1. **The Rewrite Tax**: Rewriting production C subsystems in Rust or a proof-oriented DSL (Verus, Aeneas, seL4-style clean-slate specs) is infeasible for tens of millions of lines of existing C and impossible for external kernel modules, livepatches, or upstream C repositories that refuse intrusive annotations.
2. **The Hand-Written Proof Collapse**: Even when a frontend extracts C into an interactive theorem prover (CompCert `Csyntax`, VST, ProofCert `CsemDirect`), writing bespoke per-module state machines, hand-copying CFG block indices, or unfolding 200-line manual WP proofs for every 10-line C function does not scale—and breaks silently or expensively on the very next upstream refactor.
3. **The Unverified Black-Box Gap**: Scalable static analyzers (Coccinelle, Smatch, Coverity, Clang Static Analyzer) run on unmodified C, but their analyses are heuristic, unsound, and unchecked—providing no machine-checkable proof artifact that a third party can independently verify against a minimal trust base.

---

## 2. The `klean` Thesis

`klean` closes all three gaps with a single architectural bet:

> **Separate zero-intrusion extraction (`extractor/`) from reusable, sound-once generic solvers (`solver/`), and check every discharged certificate inside the Lean 4 kernel under three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`)—with ZERO hand-written per-target models or manual proof walls.**

Concretely, `klean` treats verification like a compiler pipeline rather than artisanal theorem proving:

1. **Zero-Intrusion Front End (`extractor/` · `klean-extract`)**: Consumes unmodified C codebases directly from `compile_commands.json` (both Clang LLVM IR SSA/CFG/DWARF/inline-assembly and ProofCert `Csyntax`), producing canonical, content-addressed intermediate artifacts without touching a single line of upstream C or checking generated AST dumps into Git.
2. **Generic, Sound-Once Solvers (`solver/` · `klean-solve`)**: Instead of proving functions or kernel modules one by one by hand, `klean` proves the **soundness of generic verification engines once** inside Lean 4 (`Flow`, `Llvm` abstract interpretation & relational equivalence, `Isa` hardware replay via `x86lean`/`LNSym`, parameterized `Lifecycle` concurrency protocols, and automated `grind`/`omega` WP tactics). Target-specific rules live solely in compact, auditable **declarative `.toml` resource packs**.
3. **Honest CI-First Zero-Trust Replay**: Every certificate is replayed by Lean 4's kernel (`v4.35.0`, zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`, zero `partial def`) and audited by `AxiomGate`. What the generic solver cannot yet discharge is reported honestly as an open solver gap—driving improvements to `solver/` instead of ad-hoc hand-written workarounds.

---

## 3. Positioning Against Existing Systems

| System | Unmodified C? | Handles Full Linux IR + Inline ASM? | Machine-Checked Proof Artifact? | Scaling Mechanism | Exact Boundary vs `klean` |
| --- | :---: | :---: | :---: | --- | --- |
| **CompCert / VST** | Partial (no GNU C/Linux idioms) | No | Yes (Coq) | Manual per-function separation logic | `klean` consumes CompCert/ProofCert semantics for portable C while adding Clang LLVM IR + generic solvers for GNU C & Linux |
| **ProofCert** | Partial (standard C) | No (single-threaded C only) | Yes (Lean 4) | Per-function WP proofs | `klean` builds directly on ProofCert's `CsemDirect` foundation and adds CI-first extraction, LLVM IR Flow/Abstract/Equiv solvers, ISA discharge, and concurrency protocols |
| **Verus / Aeneas** | No (Rust rewrite) | No | Yes (SMT / Lean 4) | SMT / functional translation | Targets Rust codebases; `klean` targets existing unmodified C + inline assembly |
| **Frama-C / RefinedC / CN** | Needs source annotations | No (intrusive specs) | Partial / Coq / SMT | Inline C comments/types | Requires modifying C headers/sources; `klean` is strictly zero-intrusion via external declarative `.toml` packs |
| **Kani / CBMC** | Yes | Bounded loops, no kernel proofs | No (untrusted SAT/SMT) | Bounded model checking | Great for falsification; `klean` emits kernel-checked Lean 4 certificates + unbounded CFG/protocol invariants |
| **Smatch / Coccinelle** | Yes | Yes | No (heuristic) | Pattern matching / dataflow | `klean` brings zero-intrusion Linux-scale dataflow into Lean 4's verified kernel with explicit provenance |

---

## 4. What `klean` Proves (The Four Generic Obligations)

Every verification target reduces to the exact same four domain-agnostic property classes (codified in [DECISIONS.md](DECISIONS.md) ADR-003):

1. **Resource & Execution-Context Flow Safety** — No leaks, double/unheld releases, sleep-in-atomic bugs, or cross-configuration lock-hierarchy violations across arbitrary CFGs under declarative `.toml` packs.
2. **Data-Plane Memory & Arithmetic UB-Freedom** — No `nsw`/`nuw`/shift overflows, div-by-zero/`INT_MIN / -1`, uninitialized reads, or out-of-bounds memory accesses via kernel-sound abstract interpretation (`Interval` + `KnownBits` + pointer bounds/init) and automated VC discharge (`grind`/`omega`).
3. **Relational Patch Equivalence & Hardware ISA Refinement** — Semantic non-regression between `old.ll` and `new.ll` (livepatches, C refactors) and exact instruction-level discharge against public hardware ISA specifications (`x86lean` for x86-64, `LNSym` for ARM64).
4. **Control-Plane Parameterized Protocol & Interleaving Safety** — Arbitrary-N concurrent thread/callback safety (no use-after-free, no dangling hooks, teardown drain) via a generic declarative protocol invariant checker.

---

## 5. Flagship End-to-End Demonstrations

`klean` proves its generality—and eliminates any suspicion of single-target overfitting—across four concrete, unmodified real-world demonstrations:

1. **Mainline Linux 7.4+ Whole-Kernel & Subsystem Flow + Cross-`.config` (`PREEMPT_RT`)**:
   - Purely declarative `usecases/linux/` (**zero `.lean` files**, zero kernel Git submodule) running `klean-extract` + `klean-solve` over real Clang `LLVM=1` builds of bootable mainline Linux 7.4.0+ (`818` TUs / `16,979` functions extracted at `100.0%` with `0` unknown IR ops), proving balanced locking/RCU/refcounts and catching `PREEMPT_RT` spinlock-in-raw-spinlock violations automatically across 7 Kconfig profiles.
2. **Proof-Carrying Linux Extensions — `.ko` Modules, Livepatches (`old.ll` vs `new.ll`), and `kfunc` (`BTF_ID_FLAGS`)**:
   - Mechanically verifying out-of-tree `.ko` teardown symmetry, Livepatch dual-world transition & UB non-regression (`old_fn` vs `new_fn`), and kernel `BTF_ID_FLAGS` (`KF_SLEEPABLE`, `KF_ACQUIRE`, `KF_RELEASE`, `KF_RCU`) contracts straight from unmodified kernel builds.
3. **Real Hardware-ISA JIT & Inline-Assembly Discharge (`iovisor/ubpf` + Linux `%gs:`/`LOCK` asm)**:
   - Downstream `require klean` verifying unmodified `iovisor/ubpf` (`vm/*.c` untouched) x86-64 and ARM64 JIT instruction refinement against `x86lean` / `LNSym` ↔ `bpflean`, alongside real Linux inline-assembly site discharge (`%gs:` per-CPU counters, `LOCK` RMWs, `bt`/`bsf`/`bsr`/`bswap`).
4. **General Unmodified User-Space C Libraries**:
   - Standalone POSIX / ring-buffer / queue / parser C projects (`examples/multi`, `examples/ring`, `examples/flow`, `examples/asm`) verified zero-intrusion in CI with `klean-extract` and `klean-solve`, proving identical tooling works for any C repository with `compile_commands.json`.
