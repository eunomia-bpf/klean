# Third-Party Licenses and Provenance

This file documents all third-party formal verification libraries vendored directly
into `eunomia-bpf/leancc` (Apache-2.0). Every vendored file preserves its upstream
copyright and SPDX license header and is verified by `scripts/check_generic_only.py`
and `.klean/AxiomCheck.lean` (zero `sorry`, zero `admit`, zero `bv_decide`,
standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only).

---

## 1. MoverLogicLeanProof

- **Upstream**: https://github.com/stephenfreund/MoverLogicLeanProof
- **Pinned Commit**: `316ecc9`
- **License**: MIT License
- **Copyright**: Copyright (c) 2024 Cormac Flanagan and Stephen N. Freund
- **Vendored Path**: `solver/Solver/ThirdParty/MoverLogic.lean`, `solver/Solver/ThirdParty/MoverLogic/`
- **Scope**: Complete mechanized Lean 4 formalization of *Mover Logic: A Concurrent Program Logic for Reduction and Rely-Guarantee Reasoning* (ECOOP 2024) — effects, operational language, specs, rely-guarantee logic, soundness, instrumented semantics, canonical schedules, prefix/preservation lemmas, reduction theorem, post-commit, and assembly.
- **Modifications**: Relocated module imports under `Solver.ThirdParty.MoverLogic.*`; replaced deprecated Lean 4 `if_pos`/`if_neg` with `ite_eq_left`/`ite_eq_right` for warning-free Lean `v4.35.0` builds; prepended provenance header to each file.

### MIT License Text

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

---

## 2. eDieSeL

- **Upstream**: https://github.com/Irvinwop/eDieSeL
- **Pinned Commit**: `da86efb`
- **License**: Apache License, Version 2.0
- **Copyright**: Copyright 2026 Irvinwop
- **Vendored Path**: `solver/Solver/ThirdParty/EDSL.lean`, `solver/Solver/ThirdParty/EDSL/`
- **Scope**:
  - `EDSL/Concurrency/`: C23 atomic weak-memory event-graph model (`Model`, `HappensBefore`, `Coherence`, `OrderCoherence`, `ReleaseSequence`, `Weakening`, proved sound reflection checker `Check/*`), x86-TSO word model (`TSOWord`), linearizability & batch linearizability (`Linearizability`, `Linearizability/Batch`), call traces (`CallTrace`, `AtomicCalls`, `ModuloCounter`).
  - `EDSL/ELF/`, `EDSL/OS/AddressSpace.lean`, `EDSL/X86/{State,Memory}.lean`: kernel-checked ELF64 format parser, ELF loader, and explicit address-space/memory foundations.
  - `EDSL/WordMath/`: 64-bit word/bitvector arithmetic and bit-operation proof library (`Average`, `BinarySearch`, `Multiplication`, `Parity`, `Popcount`, `Rotation`, `Scalar`, `Signum`, `Triangular*`).
- **Modifications**: Relocated module imports under `Solver.ThirdParty.EDSL.*`; removed standalone `EDSL.Audit` / `#audit_edsl` / `#print axioms` commands in favor of Leancc's repository-wide `.klean/AxiomCheck.lean`; removed unused `Std.Tactic.BVDecide` import from `X86/State.lean`; prepended provenance header to each file.

### Apache License 2.0

Licensed under the Apache License, Version 2.0 (the "License"); you may not use
these files except in compliance with the License. A full copy of the Apache
License, Version 2.0 is included in the repository root `LICENSE` file and at
http://www.apache.org/licenses/LICENSE-2.0.
