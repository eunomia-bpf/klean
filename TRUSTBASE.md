# Trust Base

klean's proof checker chains:
1. `csyntax2sexp-rs` export of unmodified C source (ProofCert, LGPL-2.1-or-later).
2. ProofCert Lean 4 `CsemDirect` semantics and weakest-precondition calculus.
3. Lean 4 kernel (v4.35.0) with `AxiomGate`: only `propext`,
   `Classical.choice`, `Quot.sound`.
4. `Klean/Lifecycle.lean` control-plane model.
5. `EnvSpec` external-symbol contracts tagged `verified` or `assumed`; assumptions
   remain explicit until locked.
