# Third-Party Notices and Licenses

`eunomia-bpf/leancc` is licensed under the **MIT License**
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

### 2. MachCSL

[Upstream source](https://github.com/mit-pdos/xv6iris/tree/5cb9df992c45829f6210b3e4176962d7b7a4c408/MachCSL)
at commit `5cb9df992c45829f6210b3e4176962d7b7a4c408` (MIT).

The three files in `solver/Solver/ThirdParty/MachCSL/` include provenance
headers and retain the upstream namespace.

- `OwnAllocSame.lean` allocates two resources at one fresh name in distinct
  slots. The port uses ordered resource algebras, the additional argument
  to `UPred.ownM_unit` and Lean 4.35's `dite_eq_right`. The introductory
  comment omits application-specific examples.
- `KApply.lean` retains the three BI proofs for applying a rule with two
  spatial hypotheses. The tactic implementation and its commentary are
  omitted.
- `BvLemmas.lean` retains the core `BitVec` / `Nat` facts that use only
  `decide`, `simp`, `omega` and `BitVec` lemmas: zero-extension of a
  16-bit word to 32 bits, sign/zero-extension immediates, the sign-bit
  rule for non-negative 32-bit words, the byte-difference identity,
  `toInt` of a small `ofNat`, and injectivity of adding a small count
  to a 64-bit word. Two upstream lemmas proved only with `bv_decide`
  (`va_aligned`, `add_sext_4056`) are omitted so the file uses no
  `bv_decide`; the upstream `Std.Tactic.BVDecide` import is likewise
  omitted. `zext32_toNat` is consumed by
  `Solver.Machine.Arch.X86.Broadcast.Request.count_eq`.

```text
MIT License

Copyright (c) 2026 Massachusetts Institute of Technology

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

Leancc code is MIT-licensed and links against `verifier/` and `compcert-port/` as
separate Lake modules without relicensing them.

### 2. bpflean (`eunomia-bpf/bpflean`)

- **Upstream**: https://github.com/eunomia-bpf/bpflean
- **License**: MIT / Apache-2.0 (per upstream repository).

### 3. x86lean (`jyh/x86lean`)

- **Upstream**: https://github.com/jyh/x86lean
- **License**: Permissive open-source x86-64 ISA semantics in Lean 4 (per upstream repository).

### 4. LNSym (`leanprover/LNSym`) and transitive ELFSage (`GaloisInc/ELFSage`)

- **Upstream**: https://github.com/leanprover/LNSym (Apache-2.0), transitively depending on https://github.com/GaloisInc/ELFSage (MIT License, Copyright (c) 2024 The Charles Stark Draper Laboratory, Inc.).

### 5. eDieSeL (`Irvinwop/eDieSeL`)

- **Upstream**: https://github.com/Irvinwop/eDieSeL
- **Pinned Commit**: `da86efb8e46b1a78561cefb7a13b2809fe1723cb`
- **License**: Apache License, Version 2.0
- **Copyright**: Copyright 2026 Irvinwop
- **Location**: Pinned external Lake dependency in `lakefile.toml` / `lake-manifest.json`, fetched under `.lake/packages/edsl/`; no files are vendored under `solver/Solver/ThirdParty/`.
- **Imported modules**: `EDSL.ELF.Format`, `EDSL.ELF.Loader`, `EDSL.Concurrency.TSOWord`, `EDSL.Concurrency.C23Atomic.OrderCoherence`, `EDSL.Concurrency.C23Atomic.ReleaseSequence`, `EDSL.Concurrency.C23Atomic.Check.Soundness`, `EDSL.Concurrency.Linearizability`, and `EDSL.WordMath.Popcount` (including their upstream transitive imports). Other upstream modules are not imported.
- **Modifications**: None. The upstream modules are used unmodified as a Lake dependency; the checked theorems in `.klean/AxiomCheck.lean` are audited against the standard axioms only.

Licensed under the Apache License, Version 2.0 (see upstream repository).

### 6. Iris-Lean v4.35.0, Batteries and Qq

Lake resolves the following unmodified Apache-2.0 packages at `v4.35.0`.

| Package | Source at the locked revision |
| --- | --- |
| Iris-Lean (subdirectory `Iris`) | [`9a4ae0df7ea421267d6cbed9496a3845dd14e1e1`](https://github.com/leanprover-community/iris-lean/tree/9a4ae0df7ea421267d6cbed9496a3845dd14e1e1/Iris) |
| Batteries | [`66e469188fe07963e5cf666c7d4433f45b8131c5`](https://github.com/leanprover-community/batteries/tree/66e469188fe07963e5cf666c7d4433f45b8131c5) |
| Qq | [`dce0ad79c486cb1fb504af04f953c3466b0c6db8`](https://github.com/leanprover-community/quote4/tree/dce0ad79c486cb1fb504af04f953c3466b0c6db8) |

The local `Solver.ThirdParty.Iris` module derives a framed ownership update
using the upstream resource algebra and separation logic.

Upstream Iris-Lean `NOTICE`

> Iris-Lean — Copyright (c) 2022–2026 The Iris-Lean Contributors.
> Prior per-file copyright notices are preserved in this repository's git history (tag `copyright-notices`).

<details>
<summary>Apache License, Version 2.0 (identical in all three packages)</summary>

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

</details>

## C. External verification reference

### opencompl/lean-mlir

- Repository: https://github.com/opencompl/lean-mlir
- Revision: `b8c4a771319a044854a4bbb49b8821381ef86ff8`
- License: [Apache-2.0](https://github.com/opencompl/lean-mlir/blob/b8c4a771319a044854a4bbb49b8821381ef86ff8/LICENSE)
- Source header: “Released under Apache 2.0 license as described in the file LICENSE.”

`tests/llvm/test_lean_mlir_alignment.py` reads the pinned
`LeanMLIR/LeanMLIR/{Framework/Refinement,Util/Poison,Dialects/LLVM/Semantics}.lean`
and `SSA/Projects/InstCombine/ForStd.lean` from Git objects in
`LEAN_MLIR_REF` or directly from the pinned revision. It elaborates the selected
declarations in memory, omitting unrelated imports, attributes and proofs.
Lean 4.35 reducibility annotations on `Refinement.ofEq` and `LLVM.IntW`
leave their bodies unchanged. The upstream package requires nightly Lean
and Mathlib. No upstream code is redistributed or linked into the solver.

`Solver.Llvm.UpstreamBridge` proves the correspondence for integer scalars.
The projection identifies immediate failure and deferred poison only for
comparison with `PoisonOr`. Leancc retains their distinction during execution.
Signed division and remainder follow this revision's special case for i1.
Sign extension masks the source word before interpreting its sign.
Truncation correspondence covers destination widths up to the source width.
Leancc retains its existing sign check for a malformed widening `trunc nsw`.
