# Third-Party Notices

## compcertlean-verifier (facebookresearch/proofcert)

Repository: https://github.com/facebookresearch/proofcert
License boundary (per upstream README / NOTICE):

| Path | License |
|---|---|
| `compcert-port/` | LGPL-2.1-or-later (Lean port of CompCert 3.17 Csem, memory model, s-expression loader, Rust exporter `csyntax2sexp-rs`) |
| `verifier/` | Apache-2.0, except the six LGPL-2.1-or-later modules listed in upstream `NOTICE` |
| `exporter/` | optional OCaml/Rocq exporter; mixed LGPL-2.1-or-later and Apache-2.0 per file header |
| `tools/`, etc. | Apache-2.0 |

Upstream license headers are preserved. klean code is Apache-2.0 and links against
`verifier/` and `compcert-port/` as separate modules without relicensing them.
