# Technical Design (`DESIGN.md`)

**Status:** Frozen v1.3 (2026-12-31)
**Supersedes:** Legacy `docs/architecture.md`, `docs/m1.md`, `docs/roadmap.md`
**Companion Documents:** [STORY.md](STORY.md) · [DECISIONS.md](DECISIONS.md) · [TRUSTBASE.md](TRUSTBASE.md)

---

## 1. Frozen System Architecture

`klean` is strictly partitioned into **two top-level directories**, **two standalone commands**, a declarative environment layer (`EnvSpec/`), and a thin compatibility umbrella (`Klean/`):

```text
Unmodified C / compile_commands.json / Kbuild (LLVM=1)
                     │
                     ▼
┌──────────────────────────────────────────────────────────┐
│  extractor/   (command: `klean-extract` / `klean extract`)│
│  • extractor/Extractor/  (ProofCert Csyntax + CC DB)     │
│  • extractor/llvm/       (Clang LLVM IR SSA/CFG/DWARF)   │
│  Zero proofs, zero target models, streaming per-TU.      │
└────────────────────┬─────────────────────────────────────┘
                     │  Frozen Data Boundary:
                     │   - typed LLVM IR (.ll) & `functions.jsonl`
                     │   - `asm-sites.jsonl` (canonical inline asm)
                     │   - ephemeral ProofCert `Csyntax` + AST hashes
                     │   - declarative `pack.toml` / `.klean.toml`
                     ▼
┌──────────────────────────────────────────────────────────┐
│  solver/      (command: `klean-solve` / `klean solve`)   │
│  1. Flow Solver      (Solver.Flow + EnvSpec.FlowScan     │
│                       + solver/flow/{solve,cache,summary})│
│  2. LLVM Data-Plane  (Solver.Llvm.{Memory,Semantics,     │
│                       Summary,Abstract,Equiv})           │
│  3. Hardware ISA     (Solver.Isa.{X86,Arm,AsmDischarge}  │
│                       + solver/isa/discharge.py)         │
│  4. Protocol & WP    (Solver.Lifecycle.Protocol          │
│                       + Solver.Tactics + grind/omega)    │
│  5. Zero-Trust Gate  (Solver.AxiomGate + AxiomSelftest)  │
└────────────────────┬─────────────────────────────────────┘
                     │
                     ▼
   Lean 4.35.0 Kernel Check (`{propext, Classical.choice, Quot.sound}`)
   + CI Summary (`klean-summary.md`, `flow.jsonl`, `asm.jsonl`)
```

### Package Dependency DAG (Acyclic, Zero Mathlib, Zero Path Deps)

```text
compcertlean / compcertlean-verifier / bpflean / x86lean / lnsym
                             │
                             ▼
                     Solver (`solver/`)          exe: `klean-solve`
                             │
                             ▼
                     EnvSpec (`EnvSpec/`)
                             │
                             ▼
                   Extractor (`extractor/`)      exe: `klean-extract`
                             │
                             ▼
                     Klean (`Klean/`)            exe: `klean` (umbrella + shims)
```

---

## 2. Frozen CLI Contract

### 2.1 `klean-extract` (and `klean extract`)
- `klean-extract csyntax <file.c> <Mod> [--ns NS] [--out-dir DIR] [--cflag FLAG]...`
  Extracts unmodified C into ephemeral ProofCert `Csyntax` Lean AST via `csyntax2sexp-rs` + `CompCert.Driver.Load`.
- `klean-extract llvm --build-dir <dir> --work-dir <ir> [--json <out>] [--asm-jsonl <sites>] [--pack <pack.toml>] [--ccache-dir <dir>]`
  Replays Clang compilation commands from `compile_commands.json` one TU at a time (bounded RAM), parses canonical LLVM IR SSA/CFG/DWARF GEP paths, and emits typed function & inline-assembly site records.

### 2.2 `klean-solve` (and `klean solve`)
- `klean-solve flow --work-dir <ir> [--emit-lean <dir>] [--shard-size N] [--json <out>]`
  Computes CFG fixed-point invariants and emits kernel-checkable `Solver.Flow` / `EnvSpec.FlowScan` Lean certificate shards.
- `klean-solve cache --work-dir <ir> --cache <sqlite> [--pack <pack.toml>] [--graph-jsonl <graph>] [--specs <json>] [--jobs 1|2]`
  Content-addressed incremental Flow replay (`ir_hash` covers target, function IR, referenced type layouts, local metadata & attribute groups; ignores debug locs) with isolated failed-shard retry and `AxiomGate` audit.
- `klean-solve asm <sites.jsonl> --json <report.json> [--mapping <jsonl>] [--llvm-mc <bin>]`
  Assembles canonical inline-assembly sites via `llvm-mc` and discharges sequential hardware state effects in Lean against `x86lean` (x86-64) and `LNSym` (AArch64), keeping unsupported privileged instructions explicitly in `PrivAsmTCB`.
- `klean-solve conformance [out.json]`
  Emits verified conformance vectors cross-checked against compiled C binaries.
- *(Frozen v1.1 planned subcommands in `solver/Solver/CLI.lean`)*:
  - `klean-solve abstract --work-dir <ir> [--json <out>]` — generic LLVM abstract interpreter (`Interval` + `KnownBits` + pointer bounds/init) and loop-bound / termination rank checker.
  - `klean-solve equiv <old.ll> <new.ll> [--fn <name>] [--pack <pack.toml>]` — generic relational refinement & UB non-regression checker.
  - `klean-solve protocol <protocol.toml>` — generic parameterized arbitrary-N protocol invariant checker.
  - `klean-solve end2end --work-dir <ir> --cache <sqlite> [--pack <pack.toml>] [--asm-report <json>]` — whole-kernel bottom-up compositional closure + monotonic TCB ledger.

### 2.3 `klean verify` (Umbrella Pipeline)
- `klean verify [--config .klean.toml] [--update-store | --flow-report]`
  Strictly orchestrates `extractor/` -> `solver/` -> `AxiomGate` with ephemeral ASTs (zero generated Lean committed to the target repo) and emits `klean-summary.md`, `flow.jsonl`, and `asm.jsonl`.

---

## 3. Frozen Data Boundary Contracts

### 3.1 Declarative Project Configuration (`.klean.toml`)
```toml
backend = "llvm"                       # "llvm" or "csyntax" (default: "csyntax")
compile_commands = "compile_commands.json"
targets = ["src/a.c", "src/b.c"]       # empty => all C units in compile_commands.json
flow_pack = "packs/rules.toml"         # optional declarative resource pack (llvm backend)
env_packs = ["posix"]                  # optional EnvSpec contract packs (csyntax backend)
proofs = "proofs"                      # Csyntax proof modules directory
proof_store = "proofs"                 # content-addressed AST hash store
```

### 3.2 Declarative Resource Pack (`pack.toml`)
Resource semantics are **never hardcoded** in `solver/`. Packs declare effects, guards, assembly bindings, and function boundary contracts:
```toml
[calls.<symbol>]
acquire = "<resource>"                 # pushes <resource> onto held state
release = "<resource>"                 # pops <resource>; fails if unheld
forbid_while = ["<r1>", "<r2>"]        # rejects call if any listed resource is held
requires = ["<r1>"]                    # requires listed resources to be held before call

[asm.<EnvSpec.Asm.Kind>]
requires = ["<r1>"]
forbid_while = ["<r1>"]

[asm_globals.<symbol_pattern>]
kind = "<resource>"                    # binds %gs:/per-CPU asm sites to resource actions

[functions.<symbol>]
entry = ["<r1>"]                       # resources expected held on function entry
exit = ["<r1>"]                        # resources expected held on normal return

# Target-agnostic pointer, taint, and resource parameters (zero kernel hardcoding in solver/)
[target]
err_ptr_range = [-4095, -1]            # configurable sentinel error-pointer range (e.g. Linux ERR_PTR)
untrusted_addrspaces = [1]             # configurable untrusted pointer address spaces (e.g. __user)
stack_limit_bytes = 8192               # configurable call-graph stack upper bound
```
*(Frozen v1.1 pack extensions)*:
- `[calls.<symbol>].cond_acquire = { on = "nonzero" | "zero" | "nonnull" | "not_is_err", resource = "<r>" }` for path-sensitive `trylock` / allocation / `IS_ERR` branches;
- `[calls.<symbol>].may_sleep = true` and automatic bottom-up interprocedural summary propagation across call graphs;
- `[kfunc.<symbol>]` / `BTF_ID_FLAGS` rule mapping (`KF_SLEEPABLE`, `KF_ACQUIRE`, `KF_RELEASE`, `KF_RCU`).

### 3.3 Extractor -> Solver Stream Records
- **`functions.jsonl`** (one JSON object per defined function):
  `{ "source": str, "function": str, "cfg": { "n": int, "entry": int, "edges": [[u,v], ...], "actions": [[b, act], ...] } | null, "entry": [str], "post": [str], "sites": [EnvSpec.Asm.Site] }`
- **`asm-sites.jsonl`** (one JSON object per inline-assembly site):
  `{ "source": str, "function": str, "site": { "arch": str, "template": str, "constraints": str, "kind": EnvSpec.Asm.Kind, ... } }`
- **Cache Key (`ir_hash`)**: SHA-256 over canonical target triple, normalized function IR text, transitively referenced LLVM type layouts, local-order numbered metadata & attribute groups (debug locations stripped), plus checker binary/olean digest and callee contract revisions.

---

## 4. Frozen Design of the Four Generic Solver Engines

### Engine 1: Multi-Resource, Path-Sensitive, Interprocedural Flow Solver (`solver/Solver/Flow.lean`, `EnvSpec/Flow*.lean`, `solver/flow/`)
- **Current verified core**: Total (zero `partial def`) `checkInv`, `checkInvH`, `checkInvE`, `EnvSpec.Flow.check`, and sequential `EnvSpec.FlowScan.check` with inductive all-finite-walk soundness theorems (`checkInvE_sound`, `EnvSpec.Flow.check_sound`).
- **Frozen upgrade path (to close open Linux 7.4 gaps without hand-written Lean)**:
  1. **Multi-resource state vectors**: Track arbitrary named resources (e.g. `raw_spinlock`, `spinlock`, `irq_depth`, `rcu_depth`, `refcount:<T>`, POSIX `fd`/`mutex`) simultaneously with explicit nest-depth and ordering rules declared in `pack.toml`.
  2. **Branch-guarded edge transitions**: Lift `icmp`/`br` polarity on `cond_acquire` calls (`trylock`, `IS_ERR`, `!= NULL`) onto typed CFG edge actions so success/failure branches carry distinct incoming states inside the same kernel-checked `checkInv` proof.
  3. **Bottom-up interprocedural summary inference**: Compute callee `(pre_held, post_delta, may_sleep, cond_effects)` in reverse topological SCC order from extracted IR and discharge each function compositionally against callee summaries (no manual helper tables).
  4. **Whole-graph extensions over the same Flow IR**: Static lock-order DAG acyclicity (AB-BA deadlock freedom), CFG dominance of capability/security checks (`capable`/`security_*`), and worst-case static call-graph stack-frame upper bounds (`alloca` sum <= stack limit).

### Engine 2: Kernel-Sound LLVM Abstract Interpreter & Bounded Termination (`solver/Solver/Llvm/`)
- **Current verified core**: Total structurally recursive `layout`/`fieldOffset` (`Memory.lean`, byte-level initialization tracking), total fuel-indexed UB-trapping `runFn`/`evalBinop` (`Semantics.lean`), ranked call-graph constant summaries (`Summary.lean`), and native-Clang differential test harness (`tests/llvm/`).
- **Frozen upgrade path (`solver/Solver/Llvm/Abstract.lean` & `Termination.lean`)**:
  1. Define a reusable lattice `AbsVal = Interval (lo hi : Int) × KnownBits (mask val : Nat) × PtrState (Null | ErrPtr | ValidPtr bounds) × Taint (Kernel | UserSpace)` and `AbsMem` (per-block allocation size + initialized byte range, catching uninitialized stack reads, `copy_to_user` infoleaks, missing `IS_ERR` checks, and direct `__user` dereferences).
  2. Implement a total abstract evaluator `absEvalFn` with widening on loop headers.
  3. Prove **once** in Lean: `theorem abstract_interp_sound : absSafe fn = true → ∀ args rt fuel, noArithmeticOrMemUB fn args rt fuel`.
  4. **Bounded Termination / Loop-Rank Checker (`Termination.lean`)**: Verify that loops on `.ko` callback/IRQ paths (and bounded C helpers) carry a strictly decreasing non-negative induction rank / explicit upper bound, proving guaranteed termination (`∃ fuel, terminates fn args fuel`) without hanging a CPU—matching eBPF's termination guarantee for unmodified C.
  5. Expose via `klean-solve abstract` so arbitrary C/LLVM functions (`.ko` callbacks, ringbuf/dynptr arithmetic, bounds checks, parsers) are certified UB-free and bounded with zero per-function hand proofs.

### Engine 3: Relational Patch Equivalence, Hardware ISA Discharge & Automated WP (`solver/Solver/Llvm/Equiv.lean`, `solver/Solver/Isa/`, `solver/Solver/Tactics/`)
- **Relational Equivalence (`Equiv.lean`)**:
  - Current core: `ObsEq`, `Refines`, `Equiv`, `UBImpl`, `runFn_mono`, `evalBinop_weaken`, `checkVectors_sound`, `agreesOnGrid_sound`.
  - Upgrade: Symbolic / abstract relational simulation (structural SSA block/register matching + abstract domain equality + call-site congruence) wired to `klean-solve equiv old.ll new.ll` for Livepatch and C refactor non-regression.
- **Hardware ISA Discharge (`Solver/Isa/*`, `solver/isa/discharge.py`)**:
  - Real `jyh/x86lean` (`X86.step` with `%gs:` segment and `LOCK` semantics) and `leanprover/LNSym` (`Arm.Decode`/`Arm.Exec`), replayed from `llvm-mc` encodings with explicit `PrivAsmTCB` accounting for Ring-0 privileged instructions.
- **Automated CsemDirect / LLVM WP Tactics (`Solver/Tactics/`)**:
  - Replace 150–200 line manual per-function WP unfolding with a reusable structural stepping + symbolic VC simplification tactic backed by Lean `v4.35.0` built-in **`grind`** and **`omega`** (both verified to depend strictly on `{propext, Classical.choice, Quot.sound}`).

### Engine 4: Parameterized Concurrency & Lifecycle Protocol Solver (`solver/Solver/Lifecycle/`)
- **Current verified core**: Arbitrary-N interleaving safety (`no_uaf`, `no_dangling_ref`, `detached_not_freeable`, reader/advance/release commutation) in `Lifecycle.lean` and `Protocol.lean`.
- **Frozen upgrade path**:
  - Factor transition systems into a declarative data representation (`ProtocolSpec`: slots, actor roles, guards, atomic transitions, safety predicates) plus a single kernel-checked `checkProtocol_sound` theorem over arbitrary-N thread interleavings—reusable across `.ko` teardown, Livepatch `KLP_TRANSITION`, BPF RCU/wq reclamation, and user-space concurrent queues with **zero hand-written `.lean` files under `usecases/`**.

---

### Engine 5: Fast Reflective Whole-Kernel End-to-End Closure & Monotonic TCB Ledger (`solver/Solver/EndToEnd.lean`)
- **Design Principle — Big Scope + Fast Replay (Zero Proof Search in Lean)**:
  - Rather than constructing millions of lines of bespoke per-function proof scripts, **all heavy solving runs outside Lean** in streaming, parallel, content-addressed native code (computing CFG fixpoints, abstract-domain witnesses, loop ranks, lock-order DAGs, stack bounds, canonical asm dedup, and bottom-up call-graph closure across all 16,979+ Linux functions in seconds to minutes).
  - Lean 4 executes **only O(N) total reflective checkers** (`FlowScan`, `AbstractCheck`, `TerminationCheck`, `EndToEnd.checkClosure`) whose soundness is proved **once**, backed by SQLite incremental caching keyed on `(ir_hash, callee_hashes)` for sub-2-second incremental re-verification.
- **Compositional End-to-End Definition**:
  - A function `f` is **end-to-end closed** iff (a) `f` passes all active local reflective checkers (`Flow` / `Abstract` / `Termination` / `Stack`), (b) every inline-assembly site in `f` is discharged by `x86lean` / `LNSym` (or Ring-0 Sail-derived semantics), and (c) every transitive callee of `f` is end-to-end closed or explicitly enumerated in the residual TCB leaf ledger.
- **Four-Level Monotonic TCB Compression Ladder**:
  1. **Bottom-up callee closure**: automatically discharge transitive callees in reverse topological SCC order instead of leaving them as black-box assumptions.
  2. **Self-discharging `EnvSpec` packs**: whenever a kernel primitive declared in `pack.toml` (e.g. `_raw_spin_lock`, `kref_put`) has its own C+asm body verified in the whole-kernel build, automatically promote it from `assumed` -> `verified` in the TCB ledger.
  3. **Systematic `PrivAsmTCB` reduction** (baseline on Linux 7.4 `build-minimal`: `15,792 / 22,069 = 71.6%` discharged, `6,277` residual):
     - First eliminate non-privileged categories via extractor/CFG lifting: inline-asm `call` (`1,469`), `callbr` / `asm goto` (`672`), `alternatives` (`534`), and `implicit-width`/fences (`317`);
     - Then discharge Ring-0 `cli`/`sti` (`674`), `rdmsr`/`wrmsr` (`531`), and `control-register` (`52`) using MIT `shina-lab/sail-x86` Ring-0 instruction semantics (re-targeted cleanly to Lean `v4.35.0`, zero Mathlib), driving whole-kernel inline-asm discharge past **90%+** with canonical template deduplication (checking tens of thousands of sites via ~100 unique certificates in seconds).
  4. **Optional binary translation validation & zero-Mathlib `iris-lean`**: for critical slices, support IR-to-`.o` machine-code equivalence checks against `x86lean`/`LNSym` and evaluate zero-Mathlib `leanprover-community/iris-lean` (`subDir = "Iris"`) as the generic multi-core ownership framing layer.

## 5. Verified Bug-Fix Patches (`patches/`)

Confirmed real bugs found in unmodified upstream codebases are never hacked into the read-only source checkout. Instead, each confirmed fix is tracked as a standard unified diff under `patches/<target>/<NNN>-<slug>.patch` (indexed in `patches/README.md`) with:
1. Pinned upstream SHA and exact `klean-extract` + `klean-solve` reproducer command showing the pre-patch finding;
2. Ephemeral `/tmp` patch-apply verification confirming the failing property now passes and `old.ll` vs `new.ll` introduces no regression;
3. Zero `.lean` files committed under `patches/` (enforced by `scripts/check_generic_only.py`).

## 6. Trust Base, Guardrails, and CI Enforcement

Every push and pull request is gated by `.github/workflows/ci.yml`:

1. **`scripts/check_generic_only.py`** (enforces [DECISIONS.md](DECISIONS.md)):
   - Requires `STORY.md`, `DESIGN.md`, `DECISIONS.md`, `extractor/Extractor/CLI.lean`, `extractor/llvm/extract.py`, `solver/Solver/CLI.lean`, `solver/flow/solve.py`, `solver/isa/discharge.py`;
   - Rejects legacy `tools/`, rejects **any `.lean` file under `usecases/`**, rejects checked-in generated `*Src.lean`/`*Prog.lean`/`*Names.lean` ASTs, rejects `.gitmodules`, rejects `"type": "path"` in `lake-manifest.json`;
   - Rejects `sorry`, `admit`, `native_decide`, `bv_decide`, `partial def`, `opaque`, and custom `axiom` across `extractor/`, `solver/`, `EnvSpec/`, and `Klean/` (outside `AxiomSelftest.lean`).
2. **Lean Kernel + `AxiomGate` + Negative `AxiomSelftest`**:
   - Builds `Solver`, `EnvSpec`, `Extractor`, `Klean`, `klean-extract`, `klean-solve`, `klean`, and `Klean.AxiomSelftest`;
   - Runs `.klean/AxiomCheck.lean` verifying all audited solver theorems depend strictly on `{propext, Classical.choice, Quot.sound}`.
3. **End-to-End Functional & Differential Suites**:
   - `tests/extractor/` (92 unit tests covering LLVM extraction, DWARF GEP, inline-asm discharge, caching, sharding, FlowScan);
   - `tests/llvm/{diff_check,ub_check,equiv_check}.py` (differential against native Clang);
   - `tests/flow/check.lean`, conformance (`34` vectors), `usecases/linux/ci/smoke.py`, and CI-first `examples/{multi,flow,asm}`.

---

## 7. Frozen Milestones & Quantified Acceptance Criteria

| Milestone | Scope | Frozen Acceptance Criteria (Zero Hand-Written Usecase Lean) |
| --- | --- | --- |
| **M-Base (Done)** | Architecture & CI-first foundation | `extractor/` (`klean-extract`) & `solver/` (`klean-solve`) split; `STORY.md`/`DESIGN.md`/`DECISIONS.md` frozen; `check_generic_only.py` in CI; Linux 7.4 `818` TUs / `16,979` fns extracted `100.0%` (`0` unknown ops); `92/92` extractor/solver tests green. |
| **M-Flow** | Multi-resource + path-sensitive + interprocedural `Solver.Flow` | Native multi-resource state + `cond_acquire` (`trylock`/`IS_ERR`/`!= NULL`) + bottom-up callee summaries in `solver/`; Linux 6-subsystem zero-handwriting coverage increases from **198 / 301 (65.8%) -> ≥ 270 / 301 (≥ 90%)**; whole-kernel `kfunc` (`BTF_ID_FLAGS`) verified purely via `.toml` packs; `PREEMPT_RT` cross-`.config` checks pass purely declaratively. |
| **M-Abstract** | Generic LLVM UB Abstract Interpreter & Bounded Termination | `solver/Solver/Llvm/Abstract.lean` (`Interval + KnownBits + PtrBounds/Init`) + `Termination.lean` (loop-rank bound checker) with single kernel-checked soundness theorems; `klean-solve abstract` automatically discharges real `.ko` / C arithmetic, bounds, stack-init, and callback termination differentially validated against Clang. |
| **M-Equiv-ISA-WP** | Relational Livepatch + ISA + Automated WP | `klean-solve equiv old.ll new.ll` proves positive & rejects buggy livepatch/C-refactor pairs; reusable `grind`/`omega` WP tactic in `solver/Solver/Tactics/` collapses per-function C WP proofs (validated downstream on `iovisor/ubpf` Draft PR `#855`); `x86lean`/`LNSym` discharge covers non-privileged Linux & JIT asm sites. |
| **M-Protocol** | Parameterized Lifecycle Protocol Solver | Declarative `ProtocolSpec` + kernel-checked `checkProtocol_sound` in `solver/Solver/Lifecycle/` discharging `.ko` teardown, Livepatch `KLP_TRANSITION`, BPF RCU/wq, and a non-kernel POSIX queue purely from `.toml` specs. |
| **M-End2End** | Whole-Kernel Fast Reflective Closure & TCB Minimization | `solver/Solver/EndToEnd.lean` + `klean-solve end2end` running over all 16,979 Linux 7.4 functions in minutes (cold) / <5s (incremental); inline-asm discharge rises from **71.6% -> >=90%** (lifting `call`/`callbr`/`alternatives` + Ring-0 system instructions); `usecases/linux/SCOREBOARD.md` reports exact whole-kernel E2E closure %, shrinking TCB ledger, and cold/incremental timings. |
