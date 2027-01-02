# Leancc

**Leancc** (`eunomia-bpf/leancc`, formerly `klean`) is an automated formal modeling and verification engine in **Lean 4** for **operating-system behavior, hardware interaction, C/C++, and LLVM-compiled code**—built around a scalable, domain-agnostic core verification kernel and targeting complete, bootable unmodified Linux kernels under `usecases/linux/`.

A generic, zero-intrusion **C / C++ / LLVM IR / Assembly -> Lean 4** formal verification framework built on two strictly separated top-level components:

- **`extractor/` (`klean-extract` / `klean extract`)**: extracts unmodified C (`compile_commands.json` -> ProofCert `Csyntax`), Clang LLVM IR SSA/CFG/DWARF, and inline-assembly sites with content-addressed fingerprints.
- **`solver/` (`klean-solve` / `klean solve`)**: houses generic formal semantics, Flow invariant solvers & total Lean kernel verifiers, LLVM UB summaries & relational equivalence, hardware ISA discharge (`x86lean` / `LNSym`), parameterized concurrency/lifecycle checking, reusable WP tactics, and `AxiomGate`.

> **Frozen Project Docs**: Read [**STORY.md**](STORY.md) (vision & positioning), [**DESIGN.md**](DESIGN.md) (frozen architecture & schemas), and [**DECISIONS.md**](DECISIONS.md) (mandatory rules). `klean` strictly enforces **generic modeling and automatic solvers only** — hand-written per-target Lean models under `usecases/`, hand-copied CFG graphs, checked-in generated AST dumps, and manual per-function WP proof walls are prohibited and rejected by CI (`scripts/check_generic_only.py`).

## Architecture at a Glance

Leancc verifies **SSA-first, unboundedly**: core algorithmic verification
(`MustReach`, `FrameContract`, `HeapInvariant` / `ListRep` / `TreeRep`,
`ModuleCert`, `FieldContract`, `CounterSchedule`, `PatchEquiv`) runs primarily
on architecture-independent LLVM SSA IR. The linked-binary layer is a thin,
generic trusted-computing-base (TCB)-compression bridge — `Translation`,
`CutpointTV.Universal.transfer`, and residual inline-assembly discharge —
rather than a second program analysis in machine code (ADR-014). Only
unbounded `∀` proofs checked by the Lean 4 kernel count as completion;
heuristic search, SMT/CHC proposers, and bounded or fixed-input concrete
replays are untrusted speedups or concrete witnesses only.

Integration is **upstream-first**: parsers, decoders, and semantics come from
permissive upstream libraries (`llvm-19-dev` C++ IR API, `pyelftools`,
`capstone`, `z3-solver` as an untrusted proposer, `x86lean`, `LNSym`,
`Iris-Lean`, `eDieSeL`), and regular expressions are prohibited for parsing
LLVM IR, C, ELF, assembly, DWARF, or Lean source in `extractor/` and
`solver/` (ADR-015). Unmodified loadable kernel modules are certified by
`ModuleCert`, and confirmed upstream bug fixes live as verified patches under
[`patches/`](patches/README.md).

## Documentation

| Document | What it covers |
| --- | --- |
| [`STORY.md`](STORY.md) | Vision and positioning: the complete bootable Linux target and the scalable core verification kernel. |
| [`DESIGN.md`](DESIGN.md) | Frozen architecture and schemas: the two-directory separation, unified `Solver.Core` semantics, and CLI/data contracts. |
| [`DECISIONS.md`](DECISIONS.md) | Mandatory rules and architecture decision records (ADRs). |
| [`docs/architecture.md`](docs/architecture.md) | Repository layout and module layering: top-level directory map, `solver/Solver/` layering, and the verification pipeline. |
| [`docs/whole-kernel-scoreboard.md`](docs/whole-kernel-scoreboard.md) | Property-relative coverage ledger: `Extracted` / `LocallyCertified` / `ConditionallyMachineVerified` / `ClosedForProperty` counts per property. |
| [`docs/ssa-counter-return.md`](docs/ssa-counter-return.md) | Case study: preemption-counter balance on a guarded SSA return. |
| [`AGENTS.md`](AGENTS.md) | Contributor onboarding, module map, layering, and local verification. |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | Getting started, MIT inbound = outbound license, third-party policy. |
| [`TRUSTBASE.md`](TRUSTBASE.md) | Trusted base: what the verification result relies on. |
| [`LICENSE`](LICENSE) | MIT License. |
| [`NOTICE`](NOTICE) | Attribution and third-party notices. |
| [`patches/README.md`](patches/README.md) | Verified upstream bug patches: format and submission guidelines. |

## Machine-Readable Ledgers

Committed, machine-readable verification ledgers under `docs/` (regenerate
them from the solvers; do not hand-edit):

| Ledger | Records |
| --- | --- |
| [`docs/cutpoint-tv-ledger.json`](docs/cutpoint-tv-ledger.json) | Cutpoint translation-validation (`CutpointTV`) certificates for extracted LLVM function bodies. |
| [`docs/field-contract-ledger.json`](docs/field-contract-ledger.json) | Field-level dispatch contracts: receiver slots, SSA call ordinals, and memory/label frames. |
| [`docs/indirect-scc-ledger.json`](docs/indirect-scc-ledger.json) | Indirect-call target and strongly-connected-component closure for linked artifacts. |
| [`docs/lkm-module-cert-ledger.json`](docs/lkm-module-cert-ledger.json) | `ModuleCert` records for unmodified loadable kernel modules. |
| [`docs/runtime-callback-closure-ledger.json`](docs/runtime-callback-closure-ledger.json) | Runtime callback closure: installed callbacks resolved to distinct callees. |
| [`docs/cross-layer-unbounded-ledger.json`](docs/cross-layer-unbounded-ledger.json) | Cross-layer unbounded results linking write cutpoints to installed instruction fragments. |
| [`docs/tv-identity-ledger.json`](docs/tv-identity-ledger.json) | Translation-validation identity keys (entry PCs, ELF symbol table and index, membership bits). |
| [`docs/whole-kernel-scoreboard.md`](docs/whole-kernel-scoreboard.md) | Property-relative coverage ledger: `Extracted` / `LocallyCertified` / `ConditionallyMachineVerified` / `ClosedForProperty` counts per property. |
| [`docs/consolidation-loc-audit.md`](docs/consolidation-loc-audit.md) | Consolidation audit: comparable source-line counts for merged checkers and module ceilings. |

## Historical / CLI Note (M1-era components)

The original `Klean/` umbrella components remain as a backward-compatible CLI
surface (`Klean/CLI.lean`: `klean onboard | lock-specs | check | evolve |
repair` over `.klean/` bundles; `Klean/AxiomGate.lean` + `AxiomSelftest.lean`
enforce the `{propext, Classical.choice, Quot.sound}` axiom set), alongside
`EnvSpec/` pluggable external-symbol contracts tagged `verified` or
`assumed`, `Klean/Lifecycle.lean` arbitrary-N lifecycle interleaving, and
`Klean/Proofs/` ProofCert WP proofs for unmodified C programs under `c/`.
New verification work targets `extractor/` + `solver/` per ADR-002 and
ADR-014.

## Build

Requires Lean 4 (`leanprover/lean4:v4.35.0`) and Rust (for `csyntax2sexp-rs`).

```sh
lake build CompCert.Driver.Load
(cd .lake/packages/compcertlean-verifier/compcert-port/tools/csyntax2sexp-rs && cargo build --release --locked --offline)
lake build
lake build klean
.lake/build/bin/klean check
```

Re-extracting C programs needs the proofcert exporter built as above plus
`gcc`/`g++` and `python3`; generated AST modules are ephemeral (never committed to Git, enforced by `scripts/check_generic_only.py`).

## Run the GitHub Action

After checking out the C project, use the composite action on a Linux runner
with Elan on `PATH`, Cargo, GCC and Python 3. For example, a project in
`lib/codec` can run this step.

```yaml
- uses: eunomia-bpf/leancc@main
  id: proofs
  with:
    working-directory: lib/codec
    config: .klean.toml
```

The defaults verify `.klean.toml` at the workspace root. Config paths are
relative to the project directory. The host step uses an explicit
`KLEAN_ROOT`, a prebuilt CLI in the workspace, or the action checkout,
in that order. It builds a missing CLI and uses the selected checkout's
Lean toolchain and packages. A successful run appends the report to the job
summary and sets `steps.proofs.outputs.summary` to the workspace-relative
path. A failed check returns the verifier's exit status.

For LLVM targets the host also needs Python 3.10+ and Clang, or LLVM
`opt` for explicit IR files. Use Python 3.11+ for TOML resource packs.
A completed LLVM check sets two additional
workspace-relative outputs, `steps.proofs.outputs.flow` for the function
verdicts and `steps.proofs.outputs.asm` for assembly sites. Either file
can be empty. A check with findings publishes all three paths and still
fails the step. A later step can use
`if: ${{ always() && steps.proofs.outputs.flow != '' }}`
to collect the files. Configuration, extraction and replay errors leave
the outputs unset.

### Prebuilt Docker image

Build from the Klean repository with BuildKit. The build verifies the ring proofs
and LLVM example offline and discards the generated files. To repeat the
ring check on the host checkout, mount the project at `/work`.

```sh
docker build -t klean-verify:latest .
docker run --rm --network=none -v "$PWD/examples/ring:/work" klean-verify:latest
```

For the Action, set `platform: docker` under `with` and supply the same
image on the runner, or set `image` to a registry reference. The container
runs without network access and writes the report and temporary files in
the mounted project. Run the composite step tests with Python 3.11+ and PyYAML
using `python3 examples/ci/test.py` or
`python3 examples/ci/test.py --image klean-verify:latest`.

## Configure verification

Both backends read a flat TOML file. Run `klean verify --config FILE` from
the project root. The default file is `.klean.toml`. Here is a Csyntax
configuration for the [multi-file example](examples/multi).

```toml
compile_commands = "compile_commands.json"
targets = [
  "src/add.c",
  "src/hex.c",
]
proofs = "proofs"
proof_store = "proofs"
```

Use quoted strings for paths. A single target can be a string or a
one-element array. Comments and trailing commas are allowed in multiline
arrays. Characters such as `#`, `,` and `=` inside a quoted path are part
of the filename. The verifier rejects tables, unknown or duplicate keys,
invalid value types and embedded NUL characters before extraction or any
proof store update. Diagnostics identify the file, line and column.

## Verify C directly in CI

After the build, run the ring-buffer example from the repository root.

```sh
export KLEAN_ROOT="$PWD"
(cd examples/ring && lake --dir="$KLEAN_ROOT" env "$KLEAN_ROOT/.lake/build/bin/klean" verify --config .klean.toml)
```

The [ring example](examples/ring) proves the return value and absence of
undefined behavior for `ring_count` on all 32-bit inputs. For a power-of-two
capacity and a mask of `capacity - 1`, the result is the wrapped distance
modulo capacity. The C harness tests empty, full and wraparound cases.
Its Lean contract checks the entry signature. Run
`lake env bash examples/ring/test.sh` to compile the harness and exercise
verification, stale hashes, failed updates, coverage and axiom checks.

Run `verify` from the C project root. Keep the config, handwritten Lean proofs
and `proofs/ast-hashes.json` in version control. Generated modules stay under
`.klean/work/verify/`. The summary in `klean-summary.md` reports the number
of declared theorems and the axioms used across the proof bundle. AxiomGate
checks every declaration in the proof modules, including unused helpers.
Only references in source theorem statements count toward function coverage.

The `proofs` directory is a Lean source root. In the
[multi-file example](examples/multi/proofs), `Specs.lean` imports
`Contracts.Add.Specs` and `Contracts.Hex.Specs` from separate subdirectories.
Each directory and file stem forms one Lean identifier. You can omit the
top-level module. Verification builds and audits every `.lean` file in the
tree, even if no other proof imports it. Keep drafts outside this directory.
Discovery skips `.git`, `.lake` and the generated verification workspace.
It rejects repeated directories, including symlink cycles. The verifier
reserves `VerifyBundle` for extracted modules and `MetaAudit` for the audit.

For Csyntax, `verify` and `onboard` read both `arguments` arrays and quoted
`command` strings in [compile_commands.json](examples/multi/compile_commands.json).
Relative compilation directories start at the project root. Each source,
include directory and forced header is resolved from the compilation directory.
The frontend preserves the order of `-I`, `-D`, `-U` and forced includes and
skips object and dependency outputs. It uses ProofCert's preprocessor.
Use explicit flags instead of shell expansions, response files or `-Wp,`.

With a database, each configured target must match an unambiguous entry.
Use a direct compiler invocation with one source operand per entry. Both
`verify` and `onboard` check that operand against `file` before extraction.
For example, `cc -include config.c -c main.c` can describe `main.c` only.
The `file` field can use an absolute path even when the command uses a
relative one. A source symlink keeps its own name and directory because
they can affect quoted includes.

Omit `targets` to discover all C files. For standalone C files, list the
targets and omit `compile_commands` when no default database exists.

### Reproducible file macros

Csyntax passes the exact source operand to the preprocessor. With a command
like `gcc -c ../src/entry.c` in `build/`, `__FILE__` in the source expands to
`"../src/entry.c"` even after the checkout moves. Standalone verification
uses the configured target. Two commands for the same target with different
input spellings are ambiguous because they can produce different strings.

For absolute inputs, use the build's `-fmacro-prefix-map=OLD=NEW` or
`-ffile-prefix-map=OLD=NEW` to remap the checkout prefix. Without a map,
absolute paths remain part of the program when it uses file macros. If an
old proof store captured the exporter's absolute path, review the changed
expansions before updating the store.

The Rust exporter calls a temporary Bash script to pass the original input
and ordered flags to GCC or `CSYNTAX2SEXP_CPP`. Use Bash 4.4 or later, an
executable temporary directory (`TMPDIR`) and leave `CSYNTAX2SEXP_LGPL` unset.
To check compilation commands and compare file macros against GCC, run

```sh
lake env python3 examples/multi/test/commands.py
lake env python3 examples/multi/test/file_macros.py
```

### C files with the same name

For a unique file like `src/add.c`, import `VerifyBundle.Add.AddProg` as
before. When two targets would produce the same module, `verify` prints
their imports before extraction. For example, `left/common.c` and
`right/common.c` use these imports.

```lean
import VerifyBundle.Left_common.Left_commonProg
import VerifyBundle.Right_common.Right_commonProg
```

A theorem mentioning only `Left_commonSrc.fn_scale` covers only the left
file, even if both files define identical static helpers. The proof store
keys each function by source path and C name. With the same set of paths,
`onboard` uses the same module names under `KleanBundle` and qualifies
repeated function names in its manifest.

Unique short names take priority. If `left_common.c` is also present, it
keeps `Left_common` and `left/common.c` gets `Left_common__2`. Ties are
resolved in path order. Adding or removing a conflicting path can change
proof imports. Reordering the compilation database leaves them unchanged.
Run `lake env python3 examples/multi/test/modules.py` to exercise these cases.

### Updating the proof store

For an intentional C change or migration from the old arity-only hashes,
run `klean verify --config .klean.toml --update-store` locally and review the
diff. Also run this once for a store without `contexts`. The store is replaced
only after the proofs and audit pass. In CI, omit `--update-store` to check
the recorded hashes.

The store records a hash of each typed function and a separate `contexts`
entry for each translation unit, including files that define only data.
This catches changes to global initializers, struct and union layouts,
external declarations and symbol visibility even when function bodies
stay the same. Run `lake env python3 examples/multi/test/context.py` to
exercise the initializer and layout checks.

### Review external contracts

For Csyntax, select the libraries to search by name in `.klean.toml`.

```toml
env_packs = ["posix", "linux-kernel"]
```

These are the two bundled packs. Earlier versions always searched both.
Omitting `env_packs` or setting it to `[]` now selects none. Unknown and
duplicate names fail before extraction, including during `--update-store`.

The summary lists each distinct external function declared across the
translation units, excluding compiler builtins and runtime helpers.
For example, selecting only `posix` reports `bounds_check` as verified,
`free` as assumed with the library's reason, and `spin_lock` as assumed
without a selected contract. This is a name lookup. It checks neither
signatures nor linkage, so a declaration can appear even if another target
defines the symbol. The labels describe the library contracts. They do
not prove the linked C implementations or change proof coverage.

Run `lake env python3 examples/multi/test/contracts.py` to check pack
selection, assumption counts and failed updates against one proof store.

## Verify LLVM resource use

Build the CLI as above. The LLVM backend needs Python 3.10+ and Clang.
Run `bash examples/flow/test.sh` with Python 3.11+ and LLVM `opt` for a
spinlock branch, an RCU section, inline assembly, a queue and failure cases.
The default example uses this configuration.

```toml
backend = "llvm"
compile_commands = "compile_commands.json"
targets = ["critical.c"]
```

Run from the project root. Use a trusted compilation database with Clang
`command` or `arguments` entries. The verifier replays each selected C command
in its recorded directory, sends IR to stdout and strips Kbuild dependency
outputs. It checks that Clang's IR `source_filename` matches the selected
input. A file passed only through `-include` cannot supply that match.
An all-`.ll` list reads those files directly through LLVM `opt` without a
database.

Set `targets = []` to check every C entry. Explicit C targets resolve from
the project root. If the file does not exist there, the exact `file` spelling
in the database can select a single source path. For example, if two build
directories each record `unit.c`, use `left/unit.c` or `right/unit.c` to
disambiguate. The verifier keeps the source symlink name for relative
includes and checks every recorded build configuration of a selected path.

For a Linux build, point `KLEAN_LLVM_BUILD_DIR` at the directory containing
`compile_commands.json`. This also selects LLVM for a discovery config with
only `compile_commands` and `targets = []`, such as `usecases/linux/klean.toml`.

```sh
export KLEAN_LLVM_BUILD_DIR=/path/to/linux-build
.lake/build/bin/klean verify --config examples/flow/linux.toml
```

The default check fails on any Flow finding. Add `--flow-report` to inventory
an entire build with unresolved findings. Both modes require successful
extraction, at least one verified graph and successful Lean replay and axiom
checks for every generated certificate. Neither mode uses a proof store.
Existing ProofCert configs keep the Csyntax backend. Set `backend = "csyntax"`
explicitly to pin it even for a discovery config.

The summary counts all functions and separately counts checked graphs and
findings. By default the checker covers direct resource and sleep calls
recognized by `solver/flow/solve.py`. It assumes an empty entry state and
requires an empty state on return. Intentional handoffs and joins with multiple states
can therefore produce findings. Each certificate proves `EnvSpec.Flow.check`
on the extracted graph, including resource balance and guards. The compiler
and lowering remain trusted. The proof does not cover C functional
correctness, lock identity or assembly semantics.
See `.klean/work/verify/flow.jsonl` for function verdicts and
`.klean/work/verify/asm.jsonl` for `EnvSpec.Asm.Site` obligations, including
unknown templates. Generated Lean shards live only for the run.

Each `verify` run clears the previous summary and JSONL reports before
reading the configuration, including when switching backends. Save reports
you want to keep before rerunning. LLVM publishes the JSONL files only
after all generated proofs pass replay and AxiomGate. If no graph can be
certified, the completed report shows why the check failed and both modes
return a nonzero exit status.

### Define a project's resource rules

Set `flow_pack` to a TOML path relative to the project root. This selects
the same rules as cached Flow replay and replaces the default call mapping.
The [queue example](examples/flow/queue) uses the following `.klean.toml`.

```toml
backend = "llvm"
targets = ["queue.c"]
flow_pack = "slots.toml"
```

Run it from the repository root with the built CLI.

```sh
export KLEAN_ROOT="$PWD"
(cd examples/flow/queue && "$KLEAN_ROOT/.lake/build/bin/klean" verify --config .klean.toml)
```

In [slots.toml](examples/flow/queue/slots.toml), `[calls.NAME]` selects a
direct call and `[asm.KIND]` selects a classified assembly site. Each rule
checks `requires` and `forbid_while` against the current state before applying
`release` and then `acquire`. The assembly report uses the same
[`asm_globals` bindings](tests/extractor/preempt.toml) as the guard check.
Unmatched sites have no resource effect.
For example, notifying a reader before publication fails even if the slot
is released later. Use distinct resource kinds for distinct obligations.
A release clears every occurrence of its kind.

`[functions.NAME]` sets the ordered `entry` and `exit` lists for each matching
definition. Omitted lists are empty. The queue's `begin_write` must return
with a slot held. The separate proof of `finish_write` assumes a slot on entry.
Callers remain responsible for satisfying that assumption. A graph is checked
when it has a matching action or a function contract. Review `flow.jsonl`
for the selected pack, ordered actions, entry and exit. Successful checks with
a nonempty interface report `contract-satisfied` and empty interfaces report
`balanced`.

A `[calls.NAME]` rule may bind a resource identity to the direct call site:
`{arg:N}` is the zero-based printed operand and `{ret}` is the call result.
For example, `acquire = "lock:{arg:0}"` and `release = "lock:{arg:0}"` track
one lock per object, so a second acquisition of the same object fails the
exclusion guard while another object stays independent. Saved values pair the
same way: `acquire = "flags:{arg:0}:{ret}"` on the save call and
`requires`/`release` of `flags:{arg:0}:{arg:1}` on the restore call only
match the saved object and value. An unresolved placeholder leaves the
function `unresolved-identity` with no certificate. Placeholders outside a
`calls` rule are rejected.

Each row also reports `contract_origin`: `proved` when the definition's own
checked CFG discharged the exact declared entry/exit interface, otherwise
`assumed`. A caller-side check never promotes another function's contract.

## Vendored Permissive-License Foundations

Under `solver/Solver/ThirdParty/`, Leancc integrates audited, zero-Mathlib,
Lean `v4.35.0`-clean proof libraries (all preserving upstream copyright and SPDX
headers):

- **`Solver.ThirdParty.MoverLogic`** (MIT, `stephenfreund/MoverLogicLeanProof`):
  mechanized Mover Logic for concurrency reduction and Rely-Guarantee reasoning.
- **`EDSL`** (Apache-2.0, `Irvinwop/eDieSeL`, pinned Lake dependency): C23 atomic
  weak-memory model (happens-before, release sequences, order coherence, proved
  reflection checker), x86-TSO word model, linearizability, kernel-checked ELF64
  loader, and 64-bit word math.

## Patches

Verified upstream bug fixes discovered during kernel and systems verification
are maintained under [`patches/`](patches/README.md).

## Contributing & Governance

- Contribution guide & MIT inbound=outbound license policy: [`CONTRIBUTING.md`](CONTRIBUTING.md)
- Repository engineering rules & architecture boundaries: [`AGENTS.md`](AGENTS.md)
- Frozen project specs & decisions: [`STORY.md`](STORY.md), [`DESIGN.md`](DESIGN.md), [`DECISIONS.md`](DECISIONS.md)

## License

MIT License. See [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and
[`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) for full license texts and
third-party attribution.

## BPF runtime models

`Klean/BPF.lean` models ringbuf reservation accounting, kernel
`bpf_ringbuf_has_space` (`c/kernel/ringbuf_space.c` extract), dynptr lifecycle,
map-in-map + `bpf_wq` async callback refcount, and trampoline RCU slots.

## Kernel `bpf_ringbuf_has_space`

`c/kernel/ringbuf_space.c` is the verbatim logic of
`bpf_ringbuf_has_space` from `kernel/bpf/ringbuf.c`; `klean` proves it in
`Klean/Proofs/RingbufSpaceGen.lean` for arbitrary mask/overwrite/positions
(`spaceG_spec`, `spaceG_safe`).

## Kernel helper extracts

`c/kernel/` holds verbatim-logic extracts of `bpf_ringbuf_has_space` (proved in
general), `bpf_ringbuf_round_up_hdr_len` and `bpf_dynptr_check_size`, each with
a Lean proof (`Klean/Proofs/RingbufSpaceGen.lean`, `KernelHelpers.lean`,
`DynptrSize.lean`), ProofCert `CSem_fun_spec_holds`/`CSem_fun_safe`
statements, and a compiled-C harness.
