# Forward selector certificates

After building the project, run from the repository root.

```sh
.lake/build/bin/klean-solve flow --reduced-product --work-dir tests/summary \
    --json .lake/forward.json --emit-lean .lake/cutpoints
python3 tests/summary/compare.py tests/summary .lake/forward.json
python3 tests/summary/check.py
```

Use a directory of extracted `.ll` files in place of `tests/summary` for
both commands that take a directory. The input directory is the inventory.
The comparison checks its file hashes and the hashes of closed SSA
definitions, then replays the checkout's existing dispatch search for the
same property with an empty residual list. The negative tests also check
that a poisoned parallel copy cannot use a newly written register and that
narrowing recovers a shift bound after widening.

## Certificate and scope

Each reachable incoming edge has a sparse map of defined registers, with
optional inclusive word intervals. Unlisted registers may be poison.
A missing edge represents bottom. The initial edge has an empty predecessor.
Search widens on non-increasing edges in block order, then recomputes the
image without widening. Lean needs only the resulting maps.

Replay reads all leading phi operands from one predecessor snapshot. It
reduces masks, signed ranges and packed pointer base plus displacement
to unsigned bounds for subsequent transfers. A final unsigned less-than
test against a literal can refine the taken edge. A load provides no
definedness fact. Calls, unresolved layouts and unsupported terminators
remain inconclusive.

Only audited proofs of `Dispatch.Verified fn false` count toward
`ClosedForProperty`. They cover defined conditional branch and switch
selectors on the emitted SSA hardware machine, for every reachable
selected CPU state starting with one word per parameter. Functions
without selectors receive no credit. Earlier faults, termination,
memory safety and correspondence to linked bytes remain outside this
property.
