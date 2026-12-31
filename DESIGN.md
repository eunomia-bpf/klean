# Technical Design (`DESIGN.md`)

**Status:** Frozen v2.0 (2026-12-31)
**Supersedes:** `DESIGN.md` v1.3 (five-engine batch architecture)
**Companion Documents:** [STORY.md](STORY.md) · [DECISIONS.md](DECISIONS.md) · [TRUSTBASE.md](TRUSTBASE.md)

---

## 1. Frozen v2.0 System Architecture: One Authoritative Machine Semantics, Multiple Sound Views

**Leancc** (formerly `klean`) preserves strict **two-directory / two-command separation** (`extractor/` + `solver/`), **zero `.lean` under `usecases/` or `patches/`**, and **zero target-specific struct/symbol hardcoding**—while replacing fragmented per-engine islands with **one unified kernel-hardware execution semantics (`solver/Solver/Core/`)**:

```text
Unmodified C / compile_commands.json / Kbuild (LLVM=1) / ELF
                         │
                         ▼
┌────────────────────────────────────────────────────────────┐
│  extractor/   (`klean-extract` / `klean extract`)          │
│  • extractor/Extractor/  (ProofCert Csyntax + CC DB)       │
│  • extractor/llvm/       (LLVM IR, DWARF layouts, ASM,     │
│                           build manifest & artifact hashes)│
│  Zero proof search, zero target hardcoding, streaming.     │
└────────────────────────┬───────────────────────────────────┘
                         │  Frozen Artifact & Pack Boundary
                         ▼
┌────────────────────────────────────────────────────────────┐
│  solver/      (`klean-solve` / `klean solve`)              │
│                                                            │
│  [1] Solver/Core/  — ONE Authoritative LTS Semantics       │
│      Platform · State (MachineState + erasable GhostState) │
│      Event · Effect · Step · Trace · Refinement · View ·   │
│      Contract (pre/post/rely/guarantee/effects/assumptions)│
│                                                            │
│  [2] Solver/Lang/ + Solver/Machine/                        │
│      • Lang: LLVM (poison/freeze), ProofCert C, CoreIR     │
│      • Machine: Arch/{X86,Arm}, Interrupt, Device, Bus,    │
│                 DMA, IOMMU, MMU/TLB, MemoryModel           │
│                                                            │
│  [3] Solver/Analysis/  — Sound Views over Core.Step        │
│      Flow View · Value/Memory View · Protocol/Ownership    │
│      View · Progress View · Relational/Livepatch View      │
│      (lifted via one-time View.frame_lift localization)    │
│                                                            │
│  [4] Solver/Certificate/ + AxiomGate                       │
│      External native search -> compact certificates ->     │
│      Lean reflective check + semantic composition          │
│      + explicit residual assumption premises               │
└────────────────────────┬───────────────────────────────────┘
                         │
                         ▼
  Lean 4.35.0 Kernel Check (`{propext, Classical.choice, Quot.sound}`)
  + Machine-Level Theorem + 4-Tier Property-Relative Coverage Report
```

### Package Dependency DAG (Acyclic, Zero Mathlib, Zero Path Deps)

```text
compcertlean / compcertlean-verifier / bpflean / x86lean / lnsym
                             │
                             ▼
                     Solver (`solver/`)          exe: `klean-solve`
                       ├── Solver.Core           (unified LTS, View, Frame, Contract)
                       ├── Solver.{Lang,Machine} (LLVM/C + Arch/IRQ/Device/DMA/MMU/Mem)
                       ├── Solver.{Flow,Llvm,Isa,Lifecycle,EndToEnd,Tactics}
                       └── Solver.AxiomGate
                             │
                             ▼
                     EnvSpec (`EnvSpec/`)        (typed contracts, hardware & pack schemas)
                             │
                             ▼
                   Extractor (`extractor/`)      exe: `klean-extract`
                             │
                             ▼
                     Klean (`Klean/`)            exe: `klean` (umbrella + compatibility shims)
```

---

## 2. Core Mathematical Center (`solver/Solver/Core/`)

Every proof module and specialized solver connects to one shared execution model:

1. **`Platform` & `MachineState` (`Platform.lean`, `State.lean`)**:
   - `MachineState Σ` unifies per-CPU state (`arch`, `control`, `tlb`, `pending`), `PhysicalMemory`, parameterized `MemoryState` (`Sequential`, `SC`, `x86-TSO`, `Arch`, `Device`), autonomous `devices`, separate `InterruptController`, `IommuState` (`VA -> PA <- IOVA`), and in-flight `BusState`.
   - Proof-level `GhostState` (`ownership`, `resources`, `protocols`, `history`) stays strictly separate from physical CPU state and requires a `GhostErasure` proof showing ghost tracking never blocks real machine behaviors.
2. **`Event` & `Effect` (`Event.lean`, `Effect.lean`)**:
   - Typed `Event` alphabet covers normal/atomic/fence memory ops, privileged system registers, page walks/TLB invalidation, MMIO/PIO, DMA reads/writes/completions/IOTLB invalidation, separated `irqRaise` vs `irqDeliver`/`irqReturn`, syscalls/exceptions, external calls, and faults.
   - Language frontends (`ProofCert C`, `LLVM` with `poison`/`freeze`, `x86lean`, `LNSym`) preserve language-specific local semantics while emitting typed `Effect` requests handled by the unified `Step` relation.
3. **`Step`, `Trace` & `Refinement` (`Step.lean`, `Refinement.lean`)**:
   - Authoritative small-step transition `MachineSemantics Σ` (`step : MachineState Σ → Label → MachineState Σ → Prop`) covering CPU instructions, memory propagation, autonomous device transitions, DMA transactions, interrupt delivery, exceptions, translations, bus completion, and environment steps.
   - `Steps` (finite traces), `Reachable`, `Reachable.invariant_induction`, `ForwardSim`, `ForwardSim.sound_steps`, `ForwardSim.sound_safety`, and `ForwardSim.comp`.
4. **`View` & `frame_lift` (`View.lean`)**:
   - Any analysis engine defines a `View M` (`AbsState`, `represents`, `transfer`, `sim`) and inherits `View.sound_reachable` and `View.sound_certificate` for O(N) reflective checking.
   - **`View.frame_lift`** proves once that a local analysis observing only `proj : MachineState Σ → LocalState` lifts directly to full `MachineState Σ` safety whenever unrelated machine steps preserve `proj`—allowing 16,979+ pure/local functions to check rapidly without unfolding APIC/MMU/DMA.
   - **`View.product`** composes multiple sound views over the *same* `M : MachineSemantics Σ` into one semantic safety theorem on `Reachable M init s`.
5. **`Contract` & Semantic Composition (`Contract.lean`)**:
   - Concurrent `Contract Σ` carries `(pre, post, rely, guarantee, traceSafe)`.
   - Per **ADR-008**, an assumption in `List Assumption` (`softwareContract | deviceSpec | archPrivilege | memoryModel | binaryBinding | compilerFlag`) is eliminated **only** when backed by a concrete `ContractSatisfied M c` proof (`dischargeAssumption`), never because a callee passed unrelated local checks.
   - Per **ADR-009**, `semantic_certificate_compose` derives machine safety under explicit `AllAssumptionsHold residual`.

### Top-Level Target Theorem Shape
```lean
theorem verified_machine_safety
    (M : MachineSemantics Σ) (init : MachineState Σ)
    (V : View M) (cert : Cert) (residual : List Assumption)
    (hcheck : checkSystem cert = true)
    (hassum : AllAssumptionsHold residual)
    (hinit  : V.represents a₀ init) :
    ∀ s, Reachable M init s → Safe s
```
Lifting LLVM-layer safety to linked machine binaries additionally requires a translation-validation or binary-binding refinement `ForwardSim MachineExec LlvmExec` (otherwise reports explicitly stop at the LLVM layer).

---

## 3. First-Class Hardware Interaction Modeling (`solver/Solver/Machine/`)

Hardware interaction is a core, zero-kernel-coupling subsystem parameterized by declarative hardware/device packs:

1. **CPU Architectural & Privileged Layer (`Machine/Arch/{X86,Arm}`)**:
   - Models `CR0/CR2/CR3/CR4/EFER`, MSRs, `GS_BASE`/`KERNEL_GS_BASE` (`swapgs`), `RFLAGS.IF` + x86 `sti` 1-instruction interrupt shadow, `pushfq`/`popfq`, `invlpg`, `syscall`/`sysret`, `iretq`, and page-fault delivery.
   - Distinguishes hardware `IF = 0` from software `preempt_count` via refinement rather than equating them.
   - Splits `PrivAsmTCB` into explicit actionable categories: `ControlFlowLiftingDebt` (`call`/`callbr`/`alternatives`), `IsaContractDebt` (sequential/atomic `x86lean`/`LNSym` + explicit barrier preservation), `MissingPrivilegeSemantics`, `MissingInterruptSemantics`, `MissingDeviceSemantics`, and `MissingBinaryBinding`.
2. **Interrupt Controller & Reentrancy (`Machine/Interrupt/`)**:
   - Separates interrupt controller state (`pending`, `inService`, `masks`, `routing`, `priority`) from CPU state; keeps `irqRaise` distinct from `irqDeliver` so even single-core UP paths model normal-vs-IRQ reentrancy accurately.
3. **Generic Device / MMIO / PIO & Bus (`Machine/Device/`, `Machine/Bus/`)**:
   - Generic `DeviceSpec` (`State`, `init`, `addressMap`, autonomous `transition`, `invariant`) driven by declarative `.toml` device specs (register widths, R2C/W1C, posted writes, nondeterministic reads, autonomous device transitions, DMA ranges, completion-to-IRQ ordering, reset/cancel).
   - Zero driver/vendor names hardcoded in `solver/`; device specs enter the theorem as explicit `AssumptionKind.deviceSpec` assumptions unless refined against a hardware model.
4. **DMA, IOMMU & MMU/TLB (`Machine/DMA/`, `Machine/IOMMU/`, `Machine/MMU/`)**:
   - Strictly distinguishes `CPU VA —(MMU/TLB)→ PA ←(IOMMU/IOTLB)— Device IOVA`.
   - Models TLB caching, `invlpg`, and cross-CPU shootdown so stale-translation bugs remain detectable.
   - Unifies reclamation safety across CPU, IRQ, and DMA:
     `Free(region) ⇒ NoLiveCPU ∧ NoDeviceRights ∧ NoOutstandingDMA ∧ NoStaleTranslations`.
5. **Parameterized Memory Model (`Machine/Memory/`)**:
   - Instantiates `Sequential`, `SC`, `x86-TSO`, `Arch` (ARM/RISC-V), and `Device` ordering profiles without conflating compiler barriers, LLVM atomic orderings, `smp_mb`, `mfence`, `LOCK`, `dma_wmb`, and MMIO readbacks.

---

## 4. Frozen CLI & Data Contracts

### 4.1 `klean-extract` / `klean extract`
- `klean-extract csyntax <file.c> <Mod> [--ns NS] [--out-dir DIR] [--cflag FLAG]...`
- `klean-extract llvm --build-dir <dir> --work-dir <ir> [--json <out>] [--asm-jsonl <sites>] [--layout-jsonl <layouts>] [--pack <pack.toml>] [--ccache-dir <dir>]`

### 4.2 `klean-solve` / `klean solve`
- `klean-solve flow` / `klean-solve cache` / `klean-solve asm` / `klean-solve equiv` / `klean-solve conformance`
- Planned v2.0 subcommands over `Solver.Core`: `klean-solve abstract`, `klean-solve protocol`, `klean-solve end2end` (semantic composition + 4-tier coverage + residual assumption ledger).

### 4.3 Declarative Packs (`pack.toml` & Device Specs)
Packs strictly distinguish three typed sections (validated with zero silent platform defaults):
1. **`[target]` conventions**: `err_ptr_range`, `untrusted_addrspaces`, `stack_limit_bytes`, memory-model/arch profile.
2. **Checked contracts vs external assumptions**: `[calls.*]`, `[functions.*]`, `[asm.*]`, `[asm_globals.*]`, `[kfunc.*]` explicitly mark whether each contract is `assumed` (enters `residual` premise) or `proved` (backed by a concrete `ContractSatisfied` certificate).
3. **Device specs (`[device]`, `[registers.*]`, `[protocol.*]`)**: declarative MMIO/PIO/DMA/IRQ contracts consumed by `Solver.Machine.Device`.

---

## 5. Scaling to 16,979+ Functions Without Losing End-to-End Soundness

1. **One-Time Frame Localization (`Solver.Core.View.frame_lift`)**: Local arithmetic/bounds/resource proofs never unfold unrelated hardware subsystems; frame theorems lift them to full `MachineState` safety in O(1) proof overhead.
2. **Sparse On-Demand View Composition**: Functions activate only the views matching their observed effects (bitvector/value -> bounds/init -> resource flow -> lock/ownership -> IRQ -> device/DMA -> MMU) rather than forming a global Cartesian product.
3. **External Native Search -> Compact Certificates -> Lean Reflective Replay**: Loop invariants, call-graph SCC summaries, alias sets, and protocol invariants are discovered externally; Lean checks local edge preservation and composes certificates via `Solver.Core.Contract` and `Solver.EndToEnd` (`16,979`-node scan already replayed in `5.35s`).
4. **Content-Addressed Incremental Cache**: Keyed on semantic IR hash + layout hash + target/ABI + memory model + device specs + callee contract digests + checker version.

---

## 6. Verified Bug-Fix Patches (`patches/`) & CI Enforcement

- Confirmed upstream bugs stay outside read-only upstream checkouts as unified diffs in `patches/<target>/<NNN>-<slug>.patch` (indexed in `patches/README.md`, zero `.lean` files under `patches/`).
- `.github/workflows/ci.yml` enforces `scripts/check_generic_only.py`, full `lake build`, `AxiomGate`, `AxiomSelftest`, extractor/LLVM/Flow/EndToEnd tests, and declarative Linux smoke.

---

## 7. Frozen v2.0 Milestones & Vertical Architecture Benchmark

| Milestone | Scope | Acceptance Criteria (Zero Hand-Written Usecase Lean) |
| --- | --- | --- |
| **M-Core (v2.0 Base)** | `Solver.Core` unified semantics & ADRs | `Solver/Core/{Platform,Event,State,Effect,Step,Refinement,View,Contract}.lean` compiled, zero `sorry`/`partial def`, audited in `AxiomCheck`; `DESIGN.md` v2.0 & `DECISIONS.md` ADR-006..010 frozen. |
| **M-Lang-Machine** | Effectful LLVM (`poison`/`freeze`) + Hardware Interaction | LLVM `poison`/`freeze` semantics connected to `Solver.Core`; `Solver/Machine/{Arch,Interrupt,Device,DMA,IOMMU,MMU,Memory}` modeling `sti` shadow, `irqRaise`/`irqDeliver`, `DeviceSpec`, `VA/PA/IOVA`, TLB invalidation, and parameterized `x86-TSO`/device barriers; split `PrivAsmTCB` ledger. |
| **M-Views** | Sound Projections & Implementation Refinement | `Flow`, `Abstract`, `Lifecycle`, `Progress`, and `Equiv` connected to `Solver.Core.Step` via checked `View` / `ForwardSim` / `ContractSatisfied` theorems; object-aware resources and `spin_lock_irqsave` flag tracking; zero unverified assumption promotion. |
| **M-Vertical-Slice** | End-to-End Driver Hardware-Software Benchmark | One real Linux driver path (`C/LLVM -> inline asm/IRQ masking -> lock -> descriptor publish -> barrier -> MMIO doorbell -> autonomous Device DMA -> completion IRQ -> teardown -> reclaim`) verified for `driver_no_access_after_free`, with negative mutation checks proving deletion of barrier or device quiesce fails verification. |
| **M-Whole-Kernel** | Scaled 4-Tier Whole-Linux Closure | Reproducible 4-tier coverage (`Extracted` / `LocallyCertified` / `ConditionallyMachineVerified` / `ClosedForProperty`) across Linux 7.4+ concrete `.config` builds (`minimal-boot`, `UP`, `SMP`, `PREEMPT_RT`, `BPF`), `.ko` modules, livepatches, and `ubpf`. |
