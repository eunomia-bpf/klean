# Comparable source lines for #1015

The eight migrated checkers and their implementation hosts grew from
**3,365 to 3,451 lines** including their Python driver. The reduction is
**−86 / 3,365 = −2.555721%**. The 25% net deletion target remains open.
The file ceilings hold at 26 EndToEnd modules and 22 Linked modules.
The pinned baseline `ddef730c` has 59 `EndToEnd/*.lean` files. The
snapshot at `324db143` already had 26, after the moves into Core, Flow
and Certificate hosts. The consolidation check enforces the ceilings
on the current tree, now 18 EndToEnd and 22 Linked modules, not on
the historical baseline.

## Reproduce

Run these commands in a checkout with history through the sprint.

```sh
python3 scripts/check_consolidation_loc.py
python3 -m unittest discover -s tests/resource -p test_consolidation_loc.py
```

The 30-hour cutoff is 2027-01-02 11:40 UTC. Taking the 18-hour point
as 12 hours earlier gives the following first-parent snapshot.

```sh
git rev-list -1 --first-parent --before=2027-01-01T23:40:00Z d2a3578e
# ddef730c5d702aca8f286152733aeb0ab91156fa
```

The script pins that commit. It resolves HEAD once, counts physical lines
in committed Git blobs, includes comments and blank lines, and counts a
final unterminated line. Local edits, generated output and Lake packages
are outside the tree. Use `--base` and `--head` for a different pair of
commits. A missing revision or non-ancestor comparison fails. The module
ceilings are enforced separately from the reported 25% result.

## Snapshot at this change

The base of this change is `d2a3578e`, which already holds 26
EndToEnd modules. The only change to the counted sources here is the
removal of nine lines in `Certificate/CounterTransfer.lean`. The
scopes overlap. Each row compares the same selection on both trees.
The `after` column is therefore the tree at `324db143`, not a
current-tree measurement: it predates the wrapper fold at
`53483070`, which brought EndToEnd to 18. For current-tree counts
use `python3 scripts/check_consolidation_loc.py --head HEAD`.

| Scope | Files before → after | Lines before → after | Change | Reduction |
| --- | ---: | ---: | ---: | ---: |
| Direct `EndToEnd/*.lean` | 59 → 26 | 14,576 → 15,386 | +810 | −5.557080% |
| Recursive `Linked*.lean` | 35 → 22 | 8,157 → 9,936 | +1,779 | −21.809489% |
| All Lean under `solver/Solver/` | 417 → 285 | 94,199 → 87,431 | −6,768 | 7.184790% |
| Vendored eDieSeL | 122 → 0 | 23,548 → 0 | −23,548 | externalized |
| Solver Lean excluding eDieSeL on both sides | 295 → 285 | 70,651 → 87,431 | +16,780 | −23.750548% |
| Linked Lean with ISA bridge and linked Python | 42 → 29 | 9,929 → 11,968 | +2,039 | −20.535804% |
| Eight checkers and hosts, Lean | 11 → 8 | 2,709 → 2,810 | +101 | −3.728313% |
| Same cohort with Python | 12 → 9 | 3,365 → 3,451 | +86 | −2.555721% |

The first two rows are rooted at `solver/Solver/`. The wider linked
selection adds `solver/isa/Linked.lean` and all `linked*.py` under `solver/`.
The fixed cohort follows LinkedBlock, LinkedGraph, LinkedBound, LinkedRange,
LinkedExit, LinkedInterleave, LinkedWrites and LinkedWritesBound. It includes
the two Certificate hosts, Binary/Control and Binary/LinkedCfg, the ISA
bridge and its `linked.py` driver. It includes LinkedAllocation on the
baseline side because its code ended up in LinkedWrites. This counts whole
hosts, including feature growth. The scripts and tests added for guarded
replay are outside this cohort.

## Moves, externalization and shared execution

| Former EndToEnd source | Baseline lines | Destination | Host lines at HEAD |
| --- | ---: | --- | ---: |
| Instruction | 101 | Isa/Instruction | 101 |
| LinkedBlock | 424 | Certificate/LinkedBlock | 436 |
| LinkedGraph | 270 | Certificate/LinkedGraph | 344 |
| LinkedPointer | 312 | Certificate/LinkedPointer | 312 |
| LinkedTable | 243 | Binary/LinkedTable | 243 |

The JSON also follows four moves to Core and seven to Flow, including
Flow.lean becoming Flow/Balance.lean. The 16 original files contained
4,238 lines. Their destination files contain 4,637 lines after subsequent
edits. Both totals are already included in the solver-wide measurement.

Folding LinkedBound into the block
and graph proofs, LinkedWritesBound into LinkedWrites, and LinkedExit into
LinkedRange reduces file counts without earning a separate line credit.

Commit `523a60f0` replaced the vendored EDSL directory, EDSL.lean and
EDSLSource.lean with the pinned `edsl` Lake requirement. Its parent had
23,555 lines in that set after intervening changes. The 18-hour snapshot
has 23,548. Only the latter belongs in the baseline calculation.

Commit `3a2c62e9` replaced separate simulations and selected-path proofs
with shared decoded CFG rules for replay, interference and ranks. Measuring
that commit against its own parent on the fixed cohort gives 2,709 → 2,636
Lean lines and 3,365 → 3,278 lines with Python, a net removal of 73 and
87 respectively. This includes the new shared implementation. That local
saving is already included in the sprint delta. In this change the unused
`CounterTransfer.routed` wrapper is gone. The live proof applies
`Route.sound` and `CounterTransfer.transfer` directly.
