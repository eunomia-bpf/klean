# Using Klean from a Lean package

From the repository root, run

```sh
lake --dir=examples/downstream --keep-toolchain build
```

This package requires only the local Klean checkout. It shares the root
`.lake/packages` directory and keeps its own generated manifest out of Git.
The root manifest pins the transitive dependencies to Git revisions.

`Consumer.lean` uses ProofCert's program type, the generic JIT bounds,
x86lean, LNSym and bpflean in one module. It also calls the helper theorem
by named arguments. The build runs AxiomGate on all eight results.

The same dependency also exposes `Solver.EndToEnd`: the consumer replays a
cyclic closure certificate and uses the typed TCB deletion theorem.
