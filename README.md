# klean

Zero-intrusion formal verification and continuous proof evolution for unmodified C
and Linux kernel subsystems, built on ProofCert (CompCert 3.17 C semantics ported
to Lean 4).

## Status

Initial scaffold. See `docs/architecture.md` and `docs/roadmap.md`.

## Build

Requires Lean 4 (`leanprover/lean4:v4.35.0`) and Rust (for `csyntax2sexp-rs`).

```sh
git submodule update --init --recursive
(cd third_party/proofcert/verifier && LEAN_NUM_THREADS=4 lake build)
(cd third_party/proofcert/compcert-port/tools/csyntax2sexp-rs && cargo build --release)
lake build
```

## License

Apache-2.0. See `LICENSE`, `NOTICE`, `THIRD_PARTY_NOTICES.md`.
