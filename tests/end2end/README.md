# Reflective dependency closure

`Solver.EndToEnd` checks an indexed graph, a selection bitmap and an explicit
`TcbLedger`. Every selected node must pass its local checks. Every dependency
must name a selected, in-bounds function or a present ledger slot. The soundness
theorems cover all finite call walks, including walks through recursive cycles.
They do not prove termination, call-interface compatibility or C-to-ISA refinement.

A local Boolean is an interface to a local checker, not a semantic proof.
`reachable_safe` requires the corresponding local soundness theorem as an explicit
argument. The core does not yet assemble whole-program semantic certificates from
LLVM or expose an `end2end` CLI. Existing extraction and solver commands are unchanged.

Leaves carry a kind, key and contract revision. `checkMonotonic` permits deletion
while requiring each surviving leaf to retain its original slot and exact identity.
Changing a revision, moving a leaf or adding a leaf fails. Monotonicity is meaningful
only for snapshots using the same slot assignment and trusted contract identities.

For full selections, use `checkFullClosure_sound` with a sequential
`checkFullClosure` witness. For ledger comparison, use `checkLedgerScan_sound`.
Both produce statements about the original indexed checkers without repeatedly
unfolding large indexed arrays in kernel reduction. The compiled checkers visit
functions, dependencies and ledger slots once; replay cost also includes parsing,
reduction of certificate representations and the cost of leaf identities.

After building the package:

```sh
lake env lean tests/end2end/check.lean
python3 tests/end2end/bench.py 4096 8192 16384
```

The first command includes rejected shape, local-fact, function-bound, ledger-slot
and revision cases, plus AxiomGate checks. The second measures synthetic cyclic
certificates and sparse ledger deletion. It reports kernel replay wall time and
uses no runtime proof shortcuts. On shared hosts, hold the build lock around both.
