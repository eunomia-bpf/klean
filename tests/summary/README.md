# Forward selector certificates

After building the project, run from the repository root.

```sh
.lake/build/bin/klean-solve flow --reduced-product --work-dir tests/summary \
    --shard-size 16 --json .lake/forward.json --emit-lean .lake/cutpoints
python3 tests/summary/compare.py tests/summary .lake/forward.json
python3 tests/summary/check.py
```

Use a directory of extracted `.ll` files in place of `tests/summary` to
measure another inventory. By default the comparison replays the backward
dispatch search. To compare two audited forward runs, save the earlier
report and pass `--before earlier.json` to the comparison. Both reports
must refer to the same files. The comparison checks input hashes, function
identities and the emitted SSA hashes of closed functions.

## Step bounds for cyclic control flow

Run both searches on the same emitted functions to compare coverage.

```sh
.lake/build/bin/klean-solve flow --work-dir tests/summary --loop-visits 0 \
    --cutpoints .lake/static.json
.lake/build/bin/klean-solve flow --work-dir tests/summary \
    --cutpoints .lake/paths.json
```

The fast path ranks acyclic graphs by block. When that fails on a cycle
or disconnected block, the solver explores from entry. Each visit tracks
the incoming label, register bounds and steps already spent on that path.
All leading phi instructions read the same predecessor snapshot. Integer
operations on known words use the scalar evaluator, including overflow
flags. An exact selector determines one destination. Unknown selectors
retain every successor, including a switch default.

`--loop-visits` limits the total number of block visits explored per
function (default 384). Zero disables the fallback. If any work remains,
the fallback supplies no bound. The JSONL receipt for a successful walk
records both `visits` (the search budget) and `limit` (the largest step
count on any explored path). For example, `guarded_count` needs 257
visits and has a bound of 640 steps. Each statement and terminator costs
one step, including the truncation emitted before a narrow register switch.

The evaluator proposes a number. Kernel replay of `LoopBound.verified`
checks the emitted function and the number together. The contract bounds
every finite prefix of the selected CPU's invocation for arbitrary argument
lists and runtimes. Other CPUs and device steps do not consume this budget.
External calls and unsupported operations are excluded by the same
`internalBody` check as static ranking. The result allows faults and does
not guarantee scheduling, successful return or a bound on linked code.

## Invariants and returns

Each incoming edge carries a sparse map of defined registers with optional
inclusive word intervals. Unlisted registers may be poison. A missing edge
represents bottom. The initial edge has an empty predecessor. Search widens
on non-increasing edges in block order and then narrows. Lean checks the
resulting maps. An empty cut list in a summary row instead asks Lean to
check the parameter invariant at every block without a phi snapshot. This
saves repeated edge lookups on large switches.

Leading phi operands read one predecessor snapshot. Replay reduces masks,
signed ranges and packed pointer displacements to unsigned bounds and can
refine the taken edge of an unsigned comparison. Arithmetic checks include
shift counts, wrap flags, nonzero divisors and signed division overflow.
An exact division needs more than a nonzero divisor and stays unsupported.

For OR, the bits above the highest difference between interval endpoints
are fixed. The mask allows the differing bit and every lower bit to be
set, including bits clear at both endpoints. If these masks are disjoint
and the upper sum fits, replay checks the `disjoint` promise and bounds the
result by adding the interval endpoints. This also refines plain OR.
Overlapping masks keep plain OR defined without a bound and leave
`or disjoint` unproved.

Search first tries arbitrary external replies. When a selector needs a call
result, the solver checks the scalar ABI, layout and linkage, then includes
the actual definitions used by the proof. A flat effect name must resolve
consistently across the included bodies. The report's `dependencies` are
zero-based indices into `functions`. Each certificate digest covers the
generated declaration and proof text, including the transitive table.

A callee can establish a bound on every successful return even when one of
its own selectors is unproved. Only a row checking its own selectors can
earn dispatch credit. The recursive rule uses `Solver.CallGraph.bottomUp`.
A lower rank supplies a complete proof. At the same rank only a strictly
shorter execution can supply a result. A higher rank gives no value fact.

## Scope of the count

Each counted function contains a conditional branch or switch. An audited
`Reduced.Certified` proof supplies both of the following results.

* `Dispatch.Verified fn false` proves selector definedness on the emitted
  SSA hardware machine for a selected CPU entering with word parameters.
  This machine has no external call handler.
* `Reduced.Prefix` additionally covers returning calls on the supplied
  SSA table. A callee starts with arbitrary word arguments. Its actual
  result crosses the 64-bit effect interface. Unknown calls admit any
  reply, including poison. The `arbitrary_results` flag identifies proofs
  containing scalar placeholders, inline assembly or indirect calls.
  The prefix proof also permits these instructions to resume with an
  arbitrary scalar result. It makes no claim about their implementation.

Loads supply no definedness fact. A syntactic stack slot does not establish
private block ownership, and a constant declaration does not constrain
physical memory under arbitrary address bindings. The proofs allow earlier
faults and do not establish termination, memory safety, link resolution,
source correspondence or execution of linked bytes.

The tests include a simultaneous phi swap, widening and narrowing, a
three-body call chain, nonzero pointer returns, mutually recursive calls
and stale certificates replayed against altered definitions.

## Pointer comparisons

The scalar evaluator compares packed block and byte offset for pointer
equality. Within one block it uses the signed or unsigned 64-bit offset
order. Across blocks the embedding supplies `Rt.ptrOrder`. The default
`false` is one replay choice and gives no evidence about address order.
The selector proof covers both outcomes. Only integer comparisons against
a literal can tighten the taken edge's unsigned bound.

Standalone replay assigns each global name a symbolic nonzero pointer.
`Rt.globalAddr` can supply actual bindings, including aliases or a null
weak reference. The forward checker treats a global as an arbitrary
defined word. Unsupported pointer expressions, non-integral address
spaces and explicitly non-64-bit pointer layouts remain open.

## Pointer values across SSA choices

`choices.ll` exercises pointer literals in both branches of a selection,
predecessor-specific phi inputs and a nested return summary. An integral
64-bit pointer literal is first read at its source integer width, then
zero-extended or truncated. The same conversion applies to comparisons,
freezes, cast operands and GEP bases. An unsupported pointer expression
in a value alternative yields poison in replay. This keeps an unknown
address from silently taking the null path.

A defined condition with a known truth value requires only the selected
arm to be defined. Otherwise the checker requires both arms and joins
their full word intervals. Freezing a defined word preserves its bounds.
Freezing poison or undef provides a defined word with no bound. For
example, the two possible results in `choose_address` give a caller
the interval [3, 7] through a freeze and a call. The caller needs both
endpoints to justify its shift and remainder. The tests replay the same
certificates after changing either bound or introducing poison.
