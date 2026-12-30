# Architecture

## Layers

1. **Ingest** — unmodified C (`compile_commands.json` or standalone) exported via
   `csyntax2sexp-rs`.
2. **Data-plane** — ProofCert `CsemDirect`/WP proofs for memory safety and
   functional bounds/refcount/ringbuffer helpers.
3. **Control-plane** — `Klean/Lifecycle.lean` arbitrary-N interleaving model
   (alloc, attach, lookup, detach, rcu_free) proving no UAF, dangling ref,
   leaked active hook.
4. **Spec bridge** — `EnvSpec` standard library with explicit `verified` /
   `assumed` provenance.
5. **CLI** — `klean onboard | lock-specs | check | evolve | repair` over
   in-repo `.klean/` proof bundles, dependency-hash incremental cache,
   `Specs.lean` tamper check against `origin/main`.
6. **Falsification first** — L1 compiled-C harness attacks real compiled C and
   emits a runnable C reproducer before Lean runs.

## CLI bundle layout

`.klean/` holds `Specs.lean` (locked statements), `Proofs.lean` (imported
proofs), `AxiomCheck.lean` and `manifest.json` (FNV-1a hashes of specs,
proofs and dependencies, plus `checks` and `harnesses`). `klean lock-specs`
records the `Specs.lean` hash; `klean check` fails on a tampered spec or stale
dependency hash and compares the locked hash with `origin/main:.klean/Specs.lean`
when available; `klean evolve` refreshes proof/dependency hashes and rebuilds;
`klean repair` runs only the compiled-C harnesses and leaves the reproducer.
