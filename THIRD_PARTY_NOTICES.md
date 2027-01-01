# Third-Party Notices and Licenses

`eunomia-bpf/leancc` is licensed under the **Apache License, Version 2.0**
(see [`LICENSE`](LICENSE)). This file documents all third-party libraries
linked via Lake or vendored directly under `solver/Solver/ThirdParty/`,
including exact provenance, copyright notices, modification summaries, and
license boundaries.

---

## A. Vendored Libraries (`solver/Solver/ThirdParty/`)

Every vendored file preserves its upstream copyright and SPDX license header
and is checked by `scripts/check_generic_only.py` and `.klean/AxiomCheck.lean`
(zero `sorry`, zero `admit`, zero `bv_decide`, standard Lean 4 axioms
`{propext, Classical.choice, Quot.sound}` only).

### 1. MoverLogicLeanProof

- **Upstream**: https://github.com/stephenfreund/MoverLogicLeanProof
- **Pinned Commit**: `316ecc9`
- **License**: MIT License
- **Copyright**: Copyright (c) 2024 Cormac Flanagan and Stephen N. Freund
- **Location**: `solver/Solver/ThirdParty/MoverLogic.lean`, `solver/Solver/ThirdParty/MoverLogic/`
- **Scope**: Complete mechanized Lean 4 formalization of *Mover Logic: A Concurrent Program Logic for Reduction and Rely-Guarantee Reasoning* (ECOOP 2024).
- **Modifications**: Relocated imports under `Solver.ThirdParty.MoverLogic.*`; updated deprecated `if_pos`/`if_neg` to `ite_eq_left`/`ite_eq_right` for Lean `v4.35.0`; added provenance headers.

```text
MIT License

Copyright (c) 2024 Cormac Flanagan and Stephen N. Freund

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

### 2. eDieSeL

- **Upstream**: https://github.com/Irvinwop/eDieSeL
- **Pinned Commit**: `da86efb`
- **License**: Apache License, Version 2.0
- **Copyright**: Copyright 2026 Irvinwop
- **Location**: `solver/Solver/ThirdParty/EDSL.lean`, `solver/Solver/ThirdParty/EDSLSource.lean`, `solver/Solver/ThirdParty/EDSL/`
- **Scope**:
  - `EDSL/Concurrency/`: C23 atomic weak-memory model (`HappensBefore`, `Coherence`, `OrderCoherence`, `ReleaseSequence`, `Weakening`, proved reflection checker `Check/*`), x86-TSO word model (`TSOWord`), linearizability (`Linearizability`, `Linearizability/Batch`), call traces (`CallTrace`, `AtomicCalls`, `ModuloCounter`).
  - `EDSL/ELF/`, `EDSL/OS/AddressSpace.lean`, `EDSL/X86/{State,Memory}.lean`: kernel-checked ELF64 format parser, loader, and explicit address-space/memory foundations.
  - `EDSL/WordMath/`: 64-bit word/bitvector arithmetic proof library.
  - `EDSL/Source/`, `EDSL/Semantics.lean`: GNU C23 / GNU++26 executable source semantics, object memory/frame model, and structured/function verification-condition generators.
- **Modifications**: Relocated imports under `Solver.ThirdParty.EDSL.*`; removed standalone `EDSL.Audit` / `#audit_edsl` / `#print axioms` commands in favor of Leancc's repository-wide `.klean/AxiomCheck.lean`; removed unused `Std.Tactic.BVDecide` import from `X86/State.lean`; added provenance headers.

Licensed under the Apache License, Version 2.0 (see repository root [`LICENSE`](LICENSE)).

---

## B. Pinned External Lake Dependencies (`lakefile.toml`)

These libraries remain separate external packages fetched by Lake under
`.lake/packages/` and retain their own upstream licenses without relicensing.

### 1. compcertlean-verifier / proofcert (`facebookresearch/proofcert`)

- **Upstream**: https://github.com/facebookresearch/proofcert
- **License boundary** (per upstream README / NOTICE):

| Path | License |
|---|---|
| `compcert-port/` | LGPL-2.1-or-later (Lean port of CompCert 3.17 Csem, memory model, s-expression loader, Rust exporter `csyntax2sexp-rs`) |
| `verifier/` | Apache-2.0, except the six LGPL-2.1-or-later modules listed in upstream `NOTICE` |
| `exporter/` | optional OCaml/Rocq exporter; mixed LGPL-2.1-or-later and Apache-2.0 per file header |
| `tools/`, etc. | Apache-2.0 |

Leancc code is Apache-2.0 and links against `verifier/` and `compcert-port/` as
separate Lake modules without relicensing them.

### 2. bpflean (`eunomia-bpf/bpflean`)

- **Upstream**: https://github.com/eunomia-bpf/bpflean
- **License**: MIT / Apache-2.0 (per upstream repository).

### 3. x86lean (`jyh/x86lean`)

- **Upstream**: https://github.com/jyh/x86lean
- **License**: Permissive open-source x86-64 ISA semantics in Lean 4 (per upstream repository).

### 4. LNSym (`leanprover/LNSym`) and transitive ELFSage (`GaloisInc/ELFSage`)

- **Upstream**: https://github.com/leanprover/LNSym (Apache-2.0), transitively depending on https://github.com/GaloisInc/ELFSage (MIT License, Copyright (c) 2024 The Charles Stark Draper Laboratory, Inc.).
