# klean

Zero-intrusion formal verification and continuous proof evolution for unmodified C
and Linux kernel subsystems, built on ProofCert (CompCert 3.17 C semantics ported
to Lean 4).

## M1 components

- `Klean/AxiomGate.lean` + `Klean/AxiomSelftest.lean`: only `propext`,
  `Classical.choice`, `Quot.sound` allowed; `sorryAx`, `native_decide` and
  custom axioms rejected.
- `EnvSpec/`: pluggable external-symbol contracts (`Posix`, `LinuxKernel`) tagged
  `verified` or `assumed`.
- `Klean/Lifecycle.lean`: arbitrary-N lifecycle interleaving (`alloc`, `attach`,
  `lookup`, `release`, `detach`, `rcuFree`) with `no_uaf`, `no_dangling_ref`,
  reclaim/detach progress, rank monotonicity.
- `Klean/Proofs/`: ProofCert WP proofs + transport for unmodified C programs
  under `c/` (`bounds.c`, `ring.c`, `posix.c`).
- `Klean/CLI.lean`: `klean onboard | lock-specs | check | evolve | repair`
  over `.klean/` bundles (`Specs.lean`, `Proofs.lean`, `manifest.json`).
- `c/falsify.sh`: compile an implementation + harness; a failing binary is the
  runnable C counterexample reproducer.

## Build

Requires Lean 4 (`leanprover/lean4:v4.35.0`) and Rust (for `csyntax2sexp-rs`).

```sh
lake update --keep-toolchain
(cd .lake/packages/compcertlean-verifier/compcert-port/tools/csyntax2sexp-rs && cargo build --release)
lake build
lake build klean
.lake/build/bin/klean check
```

Re-extracting C programs needs the proofcert exporter built as above plus
`gcc`/`g++` and `python3`; generated `Klean/Testing/*{Src,Prog,Names}.lean`
modules are committed.

## Verify C directly in CI

After the build, run the ring-buffer example from the repository root.

```sh
export KLEAN_ROOT="$PWD"
(cd examples/ring && "$KLEAN_ROOT/.lake/build/bin/klean" verify --config .klean.toml)
```

The [ring example](examples/ring) proves the return value and absence of
undefined behavior for `ring_count` on all 32-bit inputs. For a power-of-two
capacity and a mask of `capacity - 1`, the result is the wrapped distance
modulo capacity. The C harness tests empty, full and wraparound cases.
Its Lean contract checks the entry signature. Run
`lake env bash examples/ring/test.sh` to compile the harness and exercise
verification, stale hashes, failed updates and coverage checks.

Run `verify` from the C project root. Keep the config, handwritten Lean proofs
and `proofs/ast-hashes.json` in version control. Generated modules stay under
`.klean/work/verify/`. The summary in `klean-summary.md` counts functions
referenced by theorem statements in each target. The
[multi-file example](examples/multi) demonstrates interface checks.

For Csyntax, `verify` and `onboard` read both `arguments` arrays and quoted
`command` strings in [compile_commands.json](examples/multi/compile_commands.json).
Relative compilation directories start at the project root. Each source,
include directory and forced header is resolved from the compilation directory.
The frontend preserves the order of `-I`, `-D`, `-U` and forced includes and
skips object and dependency outputs. It uses ProofCert's preprocessor.
Use explicit flags instead of shell expansions, response files or `-Wp,`.

With a database, each configured target must match an unambiguous entry.
Omit `targets` to discover all C files. For standalone C files, list the targets
and omit `compile_commands` when no default database exists. Run
`lake env python3 examples/multi/test/commands.py` to exercise quoted paths,
macro-only changes and invalid database entries.

For an intentional C change or migration from the old arity-only hashes,
run `klean verify --config .klean.toml --update-store` locally and review the
hash changes. Each entry now includes the target path and a fingerprint of
the typed function body and declarations. The store is replaced only after
the proofs and audit pass. In CI, omit `--update-store` to check the recorded
hashes.

## License

Apache-2.0. See `LICENSE`, `NOTICE`, `THIRD_PARTY_NOTICES.md`.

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
