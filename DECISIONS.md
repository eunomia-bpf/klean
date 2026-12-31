# Architectural Decisions

This document defines hard architectural boundaries for `klean`. All contributions and CI checks enforce these rules.

## ADR-001: Generic Modeling and Automatic Solvers Only (Prohibition on Hand-Written Per-Target Models and Proofs)

**Status:** Mandatory (enforced by CI via `scripts/check_generic_only.py`)

### Rule
`klean` is a **generic, domain-agnostic C / LLVM IR / assembly formal verification engine**. Every verification capability MUST be built as a reusable model, abstract interpreter, symbolic VC generator, or certificate verifier whose soundness is proved **once** inside `solver/`, driven by declarative configuration packs (`.toml` / `EnvSpec/`).

### Explicitly Prohibited
1. **No hand-written per-target Lean models under `usecases/`**: Do not commit bespoke state machines, resource trace lists, or custom transition systems for individual kernel modules, subsystems, or applications (e.g., hand-written `Snapshot.lean`, `Timer.lean`, `Transition.lean`, `Invariance.lean`, `Idr.lean`).
2. **No hand-copied CFG block indices or manual helper tables**: Do not copy LLVM/C basic block numbers or manual `Helper` effect lists into Lean files (e.g., `Core.lean`, `Vma.lean`) to patch over functions that the automatic solver cannot yet discharge.
3. **No hand-unfolded per-function WP proof walls**: Do not write 100+ lines of repetitive manual `wp_seq`/`wp_if`/cast stepping per small C function. Build reusable reflective VCG / WP tactics (`solver/Solver/Tactics/`) backed by kernel-checked automation (`grind`, `omega`, abstract interpretation).
4. **No checked-in generated C/LLVM AST dumps**: Do not commit generated `*Src.lean`, `*Prog.lean`, `*Names.lean`, or multi-MB `.ll`/`.json` dumps into Git. Extraction is ephemeral and CI-first.
5. **No coupling to kernel-specific or target-specific code and data structures in `extractor/` or `solver/`**:
   - NEVER hardcode target-specific struct definitions or field offsets (e.g. `task_struct`, `mm_struct`, `vm_area_struct`, `bpf_ringbuf`), symbol names (`_raw_spin_lock`, `mmput`, `copy_from_user`), error-pointer ranges (`-4095..-1`), address-space numbers (`addrspace(1)`), stack limits, or build macros (`CONFIG_PREEMPT_RT`, `BTF_ID_FLAGS`) inside `extractor/` or `solver/`.
   - Recover all struct layouts, field names, and offsets automatically from Clang LLVM IR `%struct.*` definitions and DWARF debug metadata.
   - Parameterize every target convention (`err_ptr_range`, `untrusted_addrspaces`, `stack_limit_bytes`, resource effects, security-check dominators, and symbol tags) strictly via external declarative `.toml` packs.

### Required Workflow When a Target Fails Automatic Verification
When a real C or kernel function fails automatic checking (for example due to `trylock` branch sensitivity, interprocedural helper effects, multi-resource lock/IRQ interactions, arithmetic/bitvector bounds, or concurrent interleaving):
1. Record the gap honestly as open in the measurement report.
2. Upgrade the **generic solver** in `solver/` (and/or declarative pack schema in `EnvSpec/`) with a general soundness theorem proved once in Lean.
3. Re-run the generic pipeline so every downstream target (`usecases/linux`, `ubpf`, general C libraries) benefits automatically without hand-written per-target Lean code.

---

## ADR-002: Strict Top-Level Separation of Extractor and Solver

**Status:** Mandatory (enforced by CI via `scripts/check_generic_only.py`)

`klean` separates extraction and solving into **two top-level directories** and **two standalone CLI commands**:

| Component | Top-Level Directory | Standalone Command | Umbrella Subcommand | Responsibility |
| --- | --- | --- | --- | --- |
| **Extractor** | `extractor/` | `klean-extract` | `klean extract` | Parse unmodified C / `compile_commands.json` / Clang LLVM IR / inline assembly; emit canonical typed IR, CFG, ASM sites, and content hashes. **Zero proof logic or target models.** |
| **Solver** | `solver/` | `klean-solve` | `klean solve` | Generic formal semantics, Flow invariant solver & verifier, LLVM abstract interpretation & relational equivalence, parameterized concurrency/lifecycle checker, hardware ISA discharge (`x86lean`/`LNSym`), generic WP tactics, and `AxiomGate`. **Zero target-specific hardcoding.** |

- The umbrella command `klean verify` strictly pipelines `extractor/` -> `solver/`.
- The legacy `tools/` directory is retired and prohibited; all new extraction scripts live under `extractor/` and all new solver/discharge scripts live under `solver/`.

---

## ADR-003: What `klean` Proves (Four Generic Verification Obligations)

Every use case (Linux kernel modules/livepatches/`kfunc`/subsystems, `ubpf` JIT/VM, general C libraries) reduces to the same four generic, solver-decidable property classes:

1. **Resource and Execution-Context Flow Safety (`solver/Solver/Flow.lean`, `solver/flow/`)**:
   - No resource leaks, double releases, unheld releases, sleep-in-atomic violations, or cross-configuration lock-hierarchy violations across arbitrary CFGs under declarative multi-resource, path-sensitive, interprocedural rule packs.
2. **Data-Plane Memory and Arithmetic UB-Freedom (`solver/Solver/Llvm/`)**:
   - No signed/unsigned/shift overflow traps (`nsw`/`nuw`/shift-out-of-range), division-by-zero or `INT_MIN / -1`, uninitialized reads, or out-of-bounds memory accesses, discharged via generic kernel-sound abstract interpretation (`Interval` + `KnownBits` + pointer bounds/init) and automated VC solving (`grind`/`omega`).
3. **Relational Patch Equivalence and Hardware ISA Refinement (`solver/Solver/Llvm/Equiv.lean`, `solver/Solver/Isa/`)**:
   - Old-vs-new LLVM IR refinement/equivalence and UB non-regression for livepatches and C refactors; exact inline-assembly and JIT instruction encoding discharge against real hardware specifications (`x86lean` for x86-64, `LNSym` for ARM64).
4. **Control-Plane Parameterized Protocol and Interleaving Safety (`solver/Solver/Lifecycle/`)**:
   - Arbitrary-N thread/callback interleaving safety (no use-after-free, no dangling hooks, teardown callback drain) discharged by a generic parameterized protocol invariant checker rather than per-module hand-written state machines.

---

## ADR-004: Trust Base and Repository Hygiene

- Lean `v4.35.0`, zero Mathlib, zero `"type": "path"` entries in `lake-manifest.json`, zero external kernel Git submodules (`.gitmodules` prohibited).
- Allowed axioms strictly `{propext, Classical.choice, Quot.sound}` — zero `sorry`, `admit`, `native_decide`, `bv_decide`, `opaque`, or custom `axiom` outside `Klean/AxiomSelftest.lean`, and zero `partial def` in verification semantics or checkers.

---

## ADR-005: Confirmed Upstream Bug Fixes Live Strictly in `patches/`

- Upstream source trees (such as the read-only Linux kernel checkout) are never mutated to silence findings.
- Confirmed real bugs discovered by `klean-extract` + `klean-solve` are maintained as standard unified diffs under `patches/<target>/` (indexed in `patches/README.md`) with reproducible before/after verification commands.
- Zero `.lean` files are permitted under `patches/` (enforced by `scripts/check_generic_only.py`).
