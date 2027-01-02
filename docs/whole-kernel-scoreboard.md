# Whole-kernel scoreboard

## Property-relative coverage

This scoreboard is consolidated at `5f942f10`. The [33-hour refresh](#provenance-refresh)
counts only theorems checked by the Lean 4 kernel. Heuristic searches
and unverified proposals earn no credit. Universal (∀) results quantify
over inputs satisfying their premises. The two BusyBox executions and
four recursive returns are concrete witnesses. The asynchronous TTY
path remains open.

Each row counts a separate property. A function can occur
in several rows. The SSA rows count proofs about the emitted
function on `Klean.Llvm.Effect.Hardware.machine`, except that callee execution uses
[a machine with a call stack](#write-exclusion-through-direct-callees) and selector proofs
for functions with calls use
[the machine in which calls return](#functions-that-make-calls). The linked rows count distinct
function ranges, instruction addresses, taken edges, interrupt flag updates
or data slots in the final executable. These populations overlap and differ from the SSA and
inline assembly inventories.

| Property and unit | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| [Preemption balance](#guarded-ssa-preemption), functions `1327b9f4` / `90ec706e` | 16,979 | 3,402 | 3,402 | 352 |
| [Defined branch and switch selectors](../solver/Solver/Flow/Dispatch.lean), SSA functions `7661c060` | 16,979 | 2,813 | 2,813 | 400 |
| [Write exclusion](../solver/Solver/Flow/ReadOnly.lean), SSA functions `64468253` | 16,979 | 1,545 | 1,545 | 1,545 |
| [Write exclusion with callee execution](#write-exclusion-through-direct-callees), SSA functions with direct calls `16ac775f` | 16,979 | 241 | 241 | 241 |
| [Step bound with callee execution](#step-bounds-through-direct-callees), SSA functions with direct calls `637ce749` | 16,979 | 201 | 201 | 201 |
| [Step bound](../solver/Solver/Flow/StepBound.lean), SSA functions `b28c0c4b` | 16,979 | 2,530 | 2,530 | 2,530 |
| [Step bound across straight-line assembly](#step-bounds-across-straight-line-inline-assembly), SSA functions with assembly `e63defca` | 16,979 | 1,788 | 1,788 | 0 |
| [Defined shared stores](../solver/Solver/Flow/DefinedStores.lean), SSA functions `7661c060` | 16,979 | 254 | 254 | 112 |
| [Read before write](../solver/Solver/Flow/AccessOrder.lean), SSA functions `64468253` | 16,979 | 101 | 101 | 101 |
| [Canonical sequential effects](#linked-inline-assembly), inline assembly sites `c32d1e23` | 22,069 | 21,851 | 17,722 | 15,174 |
| [Sequential write exclusion](../solver/Solver/Certificate/LinkedBlock.lean), linked x86-64 ranges `483a7a61` | 16,435 | 3,142 | 3,142 | 3,142 |
| [Scalar store footprints](../solver/Solver/EndToEnd/LinkedWrites.lean), linked x86-64 ranges `39e1e768` | 16,435 | 414 | 414 | 414 |
| [Writes from direct call continuations](#writes-from-direct-call-continuations), linked x86-64 call sites `8ff5d597` plus #999 | 48,056 | 1,300 | 1,300 | 1,300 |
| [Direct CALL round trips through scalar leaves](#direct-call-round-trips-through-scalar-leaves), linked x86-64 call sites `7ddec28d` (#829) | 48,056 | 2,455 | 2,455 | 2,455 |
| [Execution to first transfer with stores](#store-range-execution), linked x86-64 ranges `133a044a` | 16,435 | 414 | 414 | 414 |
| [Register recovery after stack allocation](#linked-entry-stack-allocation), linked entry prefixes `1df2962c` | 16,435 | 1,853 | 1,853 | 1,853 |
| [Selected CPU write exclusion under interference](../solver/Solver/EndToEnd/LinkedInterleave.lean), linked x86-64 ranges `0c1399a8` | 16,435 | 2,842 | 2,842 | 2,842 |
| [Linked preemption counter preservation](#linked-preemption-counter-preservation), x86-64 ranges `dc08bccc` | 16,435 | 982 | 982 | 982 |
| [Translated instruction fetch and write exclusion](../solver/Solver/EndToEnd/TranslatedBlock.lean), linked x86-64 ranges `c3e62dc3` | 16,435 | 1,833 | 1,833 | 1,833 |
| [Translated fetch, write exclusion, step count and TLB contents at every prefix](#translated-execution-prefixes), linked x86-64 ranges `45a20e45` | 16,435 | 2,206 | 2,206 | 2,206 |
| [Interrupt admission](../solver/Solver/Machine/Interrupt/Shadow.lean), linked CLI or STI addresses `b1c704c2` | 676 | 616 | 616 | 616 |
| [STI and HLT wake-up](../solver/Solver/Machine/Interrupt/Shadow.lean), linked adjacent pairs `28dbaadf` | 1 | 1 | 1 | 1 |
| [Scalar port exchanges](../solver/Solver/Certificate/LinkedPort.lean), linked x86-64 addresses `a4f74ffa` | 337 | 319 | 319 | 319 |
| [Polled byte trace](../solver/Solver/EndToEnd/SerialTrace.lean), linked OUT via DX addresses under driver invocation `b637a346` | 111 | 111 | 111 | 111 |
| [Absolute target and ENDBR64 step](../solver/Solver/Certificate/LinkedPointer.lean), linked slots `7b51a9c4` | 4,193 | 3,944 | 3,944 | 3,944 |
| [Function address in a register and entry decode](#function-addresses-moved-into-registers), linked MOV sites | 10,595 | 845 | 845 | 845 |
| [One indirect CALL step](#indirect-calls-at-linked-instruction-sites), `vmlinux` CALL sites | 2,193 | 2,064 | 2,064 | 2,064 |
| [Stable target and write exclusion through transfer](../solver/Solver/Certificate/LinkedPointer.lean), linked slots `bbd20f2e` | 4,193 | 1,093 | 1,093 | 1,093 |
| [Fair exit through a pointer slot under interference](../solver/Solver/EndToEnd/LinkedInterleave.lean), linked slots `b8a63fed` | 4,193 | 1,099 | 1,099 | 1,099 |
| [First-transfer step bound](../solver/Solver/Certificate/LinkedBlock.lean), linked x86-64 ranges `dd9a8de7` | 16,435 | 2,812 | 2,812 | 2,812 |
| [Selected CPU step bound under interference](#selected-cpu-write-exclusion-under-interference), linked x86-64 straight-line ranges `3140be61` | 16,435 | 2,356 | 2,356 | 2,356 |
| [Write exclusion through external conditional transfers](#write-exclusion-through-external-conditional-transfers), linked x86-64 source ranges `9dac318a` | 249 | 107 | 107 | 107 |
| [Taken conditional RIP and first destination instruction](#external-conditional-destinations), linked x86-64 edges `bf253604` | 544 | 461 | 461 | 461 |
| [Internal direct jump and destination step](#internal-direct-jumps), linked x86-64 edges `6b8dc3be` (#1949) | 27,318 | 25,710 | 25,710 | 25,710 |
| [Both successors of a conditional branch reached by an internal direct jump](#internal-direct-jumps), linked x86-64 edges `6b8dc3be` (#1949) | 3 | 3 | 3 | 3 |
| [Range-exit bound through internal direct jumps](../solver/Solver/EndToEnd/LinkedRange.lean), linked x86-64 ranges `8b3b214c` | 16,435 | 80 | 80 | 80 |

The 2,530 SSA step bounds are the historical count published at
`b28c0c4b`, on the same inventory as 1,847 at `64468253`. The 201
callee-execution bounds and the ranked-loop searches have separate
contracts. No totals here add those populations together.

- **Extracted** counts the complete input inventory for each property.
- **LocallyCertified** requires successful reflective replay and axiom audit.
  The sweep checks a binary discipline for preemption increments and
  decrements. Of 860 active functions, 645 passed, 102 released an unheld
  resource, 40 had conflicting states, 33 had conflicting exits and 40
  hit a forbidden held state in this projection. The other 16,119 functions
  have no explicit actions or declared interface in this pack. The call
  graph replay certifies 2,757 of those functions. The other 13,362
  receive no credit.
- Of the 645 active certificates, **352** close on a guarded return at
  `90ec706e`. The other 2,757 conditional Flow proofs concern transitive
  resource preservation and are outside this denominator.
- **ConditionallyMachineVerified** requires a theorem on reachable states
  of one machine, with residual assumptions in its premises.
- **ClosedForProperty** requires transitive implementation, hardware and
  artifact obligations to be settled for the named property.

### Provenance refresh

This refresh consolidates `origin/main` at revision `5f942f10`.
The rows cite the revisions that produced each result. The final row
pins the verification snapshot for the committed ledgers and source-line
audit. The proof replays were not rerun for this refresh, except for
the `5afc1c0b` (`#2071`) peer-interference replay recorded in
[Installed callback slots under peer writes](#installed-callback-slots-under-peer-writes).
The `5f942f10` (`#2069`) replay is recorded in
[Ranked total correctness for portable musl string scans](#ranked-total-correctness-for-portable-musl-string-scans).

| Refreshed area | Producing commit | Result |
| --- | --- | --- |
| [BusyBox writes and exit](#four-layer-busybox-replays) | `5602f72f` (#1554), `d270d80e` (#1797), `e9e15772` (#1620) | Two concrete fixed-input linked executions of 1,053 and 1,494 instructions |
| [Writes from direct call continuations](#writes-from-direct-call-continuations) | `3e78ab08` (#1839) | 1,300 / 48,056 direct call sites, 2,371 writes |
| [Universal translation](#universal-ssa-to-binary-translation-validation) | `f4086968` (#1936) | 2,229 strict and 2,374 body proofs |
| Inductive SSA loop bounds | `2d495ee8` (#1937) | 1,874 / 5,011 combined comparable; 3,688 expanded |
| [Guarded SSA preemption](#guarded-ssa-preemption) | `90ec706e` (#1955) | 352 / 645 guarded returns (54.57%), 3 interleaved examples |
| [Recursion and indirect calls](#recursive-scc-termination-and-linux-indirect-calls) | `bcfcf5a3` (#1908) | 27 well-founded SCCs, 19 full bounds, 4 concrete returns, 431 / 2,835 resolved sites |
| [Linked inline assembly](#linked-inline-assembly) | `c32d1e23` (#1932) | 21,851 local, 17,722 conditional, 15,174 closed |
| [Wrapper consolidation](#comparable-source-lines-for-1015) | `53483070` (#1767) | Eight wrappers folded into shared hosts |
| [Internal direct jumps](#internal-direct-jumps) | `6b8dc3be` (#1949) | 25,710 / 27,318 edges, both successors checked at 3 conditional destinations |
| [Installed callback slots under peer writes](#installed-callback-slots-under-peer-writes) | `5afc1c0b` (#2071) | 245 installation sites, 12 callees, 2 fields; counter schedules preserved under peer writes |
| [Ranked total correctness for portable musl string scans](#ranked-total-correctness-for-portable-musl-string-scans) | `5f942f10` (#2069) | Universal `MustReach` termination for extracted `strlen` and `__strchrnul`, plus a cutpoint-certificate soundness theorem |
| Current `origin/main` HEAD | `5f942f10` | Verification snapshot for [#1015](#comparable-source-lines-for-1015), 18 EndToEnd and 22 Linked modules |

| Retained evidence | Producing commit | Scope |
| --- | --- | --- |
| Whole-function mutable-memory certificates | `66f74569` (PR #1237) | 127 unmodified functions |
| 4-layer closed null-write and exit-group handoff | `e9e15772` (PR #1620) | 1 / 1 / 1 / 1 over 1,053 linked ELF instructions, final call executed |
| Console replay: syscall register restore | `6bbaa611` (PR #1213) | `entry_SYSCALL_64` save/restore bound to loaded `vmlinux` bytes |
| Console replay: RAM-coherent user stores | `3949025c` (PR #1340) | Linux 7.4 `do_syscall_64` fast-path replay |
| External `eDieSeL` Lake dependency | `523a60f0` (PR #1285) | Pinned external dependency |
| License | `e058bc5e` (PR #1302) | MIT license |

#### Inductive SSA loop bounds (`--loop-visits 0`)

The [production replay](../tests/summary/README.md#replay-of-production-cyclic-functions)
at `2d495ee8` covers all **5,011 cyclic functions** in 2,238 IR files
with 19,498 functions. Each identity is an IR file and function name.
The [inventory](../tests/summary/production/summary.json) counts 362 musl,
224 BusyBox and 4,425 Linux cyclic functions.

| Series over 5,011 functions | `27bcebe9` (#1370) | `65fcca87` (#1489) | `66962af2` (#1762) | `2d495ee8` (#1937) |
| --- | ---: | ---: | ---: | ---: |
| Strict internal body | 208 | 262 | 359 | 451 |
| Direct caller only | 446 | 609 | 1,049 | 1,423 |
| **Comparable combined** | **654** | **871** | **1,408 (28.10%)** | **1,874 (37.39%)** |
| Additional returning callers | 260 | 348 | 939 | 1,814 |
| **Expanded combined** | **914** | **1,219** | **2,347 (46.84%)** | **3,688 (73.60%)** |
| Call-free cycles | 405 | 532 | 851 | 1,080 |
| Nested lexicographic ranks | 72 | 115 | 153 | 194 |

Comparable counts sum internal bodies and direct callers. Expanded counts
add returning callers. Of the 3,688 bounds, **1,337** use recurrence
ranks and **2,351** have acyclic pricing graphs after invariant cuts.
These are universal prefix bounds under the stated assumptions.
Caller-only budgets exclude callee work. Both series
bound prefixes that may fault. Locality and nested ranks overlap these
populations. The current replay retains 260 of the 262 prior internal
bodies at their original SSA identities. The two exceptions,
`arch_irq_stat_cpu` and the archived 32-bit boot `strncmp`, are in
[retained.json](../tests/summary/production/retained.json) and
contribute nothing extra to the current denominator or totals.
The earlier `b8658368` baseline comprised 126 internal bodies and 316
direct callers, including 107 and 287 respectively in Linux.

**Memory-dependent traversals (2 → 18, different guarantees).** The two `strlen` proofs at `a7fc2dfc`
establish exit only. The [heap replay](../tests/summary/production/heap.json)
at `2d495ee8` separately proves **18 successful return completions**:
**5 universal** under their premises and **13 concrete**. The five cover
three zero-needle searches (`strchrnul`, `strchr`, `strrchr`),
two mutable-memory pointer traversals (`llist_reverse_order`,
`llist_rev`). For every
initialized private, non-poison span with first zero at offset `n` and
defined nonwrapping increments, Linux `strchrnul(x, 0)` returns the pointer
to that byte within `n + 3` block visits, and the other two searches
return within `2n + 2` and `n + 3` block visits. The two cell
reversals quantify over heap extensions of a fixed four-cell layout and
do not establish reversal for arbitrary list lengths. The 13 concrete
completions are fixed-input executions, not general claims. The
sentinel mutations are rejected for **18/18**: byte 2 changed
from 0 to 88 (66 for `memchr_inv`) breaks the span predicate, and
changing the last link to 8 violates the cell invariant. The two
exit-only proofs remain outside the eighteen, and only the three
searches are general span proofs.

**Transitive execution.** At `2d495ee8` the [cyclic pairs](../tests/summary/production/pairs.json)
cover 41 caller-plus-callee budgets and 33 concrete call-site executions.
Restricting the call site to a cycle gives **32 budgets** and **24
executed sites**. A site witness includes callee return and one resumed
caller step. Across the full set, **9** prefixes start at caller entry,
all **9** match the arguments, and **6** complete the caller return.
Of these, 3 entry prefixes and 2 returns use in-cycle sites. A separate
32-byte request executes **8** repeated calls in one caller.
The [cross-tab](../tests/summary/production/cross-tab.json) shows **0/201**
shared roots with `637ce749` (#1196). These results add no entries to
either combined series.

**Shared cutpoints.** The [executable replay](../tests/summary/production/reuse.py)
at `2d495ee8` records [one shared ReducedProduct per function](../tests/summary/production/reuse.json)
for **12 production functions** (92 cutpoints). Each uses one inference
for selector, store-payload and step-bound proofs. Narrowing one interval
per function yields **36/36** rejections across three loops and nine
acyclic functions.

#### Guarded SSA preemption

The [identity ledger](../tests/resource/preemption-identities.json) at
`90ec706e` (#1955) extends **271** guarded returns at `324db143` (#1750)
by **81** to **352/645 (54.57%)**. Of 860 active functions, 215 lack
a candidate and 293 certified entries remain open. The property covers
counter balance on a nonzero, nonwrapping return.
The [three interleaved Iris and MoverLogic examples](../tests/resource/CounterReplay.lean)
cover `bp_constraints_unlock`, `perf_lock_task_context` and `irq_has_action`.
They add no extra identities to the total.

The overlapping classes include 190 direct
calls, 137 calls while held, 49 balanced nested updates, 64 locked paths,
34 switches, four repeated conditions and 327 walks across more than two
SSA blocks.

[Proof dependencies](../tests/resource/preempt_deps.lean) retain **22/22**
live paths from eight entrypoints at `324db143`, including the paths
introduced at `810cda5f`. The check follows theorem bodies. The table
below scopes the eight Iris and MoverLogic paths from the two linked-counter
roots only, and the complete Iris and MoverLogic inventory is ten
root–target pairs across three entrypoints. `PreemptionClosure.replay`
adds two more ownership pairs, to `Iris.BI.sep_mono_left` and
`UPred.bupd_ownM_update`, without a `CounterTransfer.transfer` edge: its
third pair goes to `Solver.Core.Reachable.invariant_induction`. The eight
linked-counter paths include the following edges through
`CounterTransfer.transfer`.

| Root | Target | Witness path (from `CounterTransfer.transfer`) |
| --- | --- | --- |
| `LinkedCounter.closed` `324db143` | `Iris.BI.sep_mono_left` | `FlowOwnership.verified` → `UPred.ownM_update_frame` → `Iris.BI.sep_mono_left` |
| `LinkedCounter.closed` `324db143` | `UPred.bupd_ownM_update` | `FlowOwnership.verified` → `UPred.ownM_update_frame` → `UPred.bupd_ownM_update` |
| `LinkedCounter.closed` `324db143` | `MoverLogic.thread_effect_reducible` | `CounterTransfer.reducible` → `MoverLogic.thread_effect_reducible` |
| `LinkedCounter.closed` `324db143` | `MoverLogic.right_commute_state` | `CounterTransfer.moves` → `MoverLogic.right_commute_state` |
| `LinkedCounter.Fast.replay` `324db143` | `Iris.BI.sep_mono_left` | `Fast.closed` → `CounterTransfer.transfer` → `FlowOwnership.verified` → `UPred.ownM_update_frame` → `Iris.BI.sep_mono_left` |
| `LinkedCounter.Fast.replay` `324db143` | `UPred.bupd_ownM_update` | `Fast.closed` → `CounterTransfer.transfer` → `FlowOwnership.verified` → `UPred.ownM_update_frame` → `UPred.bupd_ownM_update` |
| `LinkedCounter.Fast.replay` `324db143` | `MoverLogic.thread_effect_reducible` | `Fast.closed` → `CounterTransfer.transfer` → `CounterTransfer.reducible` → `MoverLogic.thread_effect_reducible` |
| `LinkedCounter.Fast.replay` `324db143` | `MoverLogic.right_commute_state` | `Fast.closed` → `CounterTransfer.transfer` → `CounterTransfer.moves` → `MoverLogic.right_commute_state` |

The other 14 paths at `324db143` check the transfer itself from
`LinkedCounter.Fast.replay`, the three `PreemptionClosure.replay` pairs
above (two ownership dependencies and one machine-lift path), five
property-specific soundness proofs and the other five paths to
`Solver.Core.Reachable.invariant_induction`. The wrapper fold at
`53483070` preserves these checks.

#### Universal SSA-to-binary translation validation

At `f4086968` (#1936), **2,229 strict** and **2,374 body** proofs
hold for `∀ cpu` under their stated preconditions. The three images have
19,081 ELF entries and 16,895 matched LLVM functions. Strict requires
signature and load refinements. Body covers the complete projection
without result-range retries. Sample-only receipts earn no universal credit.

| Image at `f4086968` | Strict eligible | Strict universal | Body eligible | Body universal |
| --- | ---: | ---: | ---: | ---: |
| Linux 7.4 | 2,456 | 1,917 | 2,620 | 2,054 |
| musl 1.2.5 | 355 | 295 | 355 | 300 |
| BusyBox 1.37.0 | 21 | 17 | 33 | 20 |
| Total | 2,832 | 2,229 | 3,008 | 2,374 |

| Overlapping characteristics | Strict `d116b91b` | Strict `a74402b6` | Strict `f4086968` | Body `d116b91b` | Body `a74402b6` | Body `f4086968` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Branching | 89 | 125 | 164 | 94 | 142 | 175 |
| Memory effects | 272 | 410 | 589 | 306 | 461 | 576 |
| Framed spills | 23 | 37 | 53 | 26 | 40 | 56 |
| Mutable non-stack writes | 25 | 64 | 86 | 25 | 64 | 86 |
| Executed direct CALL | 63 | 105 | 187 | 68 | 114 | 136 |
| Executed indirect CALL | 0 | 1 | 3 | 0 | 1 | 3 |
| Tail transfers | 324 | 923 | 1,081 | 348 | 1,061 | 1,219 |
| Sample only (excluded) | 4 | 12 | 12 | 14 | 31 | 31 |

**Identity reconciliation.** [The comparison](../solver/isa/tv_report.py)
at `f4086968` keys receipts by image, entry PC and symbol. The
[disjoint membership classes](https://github.com/eunomia-bpf/leancc/pull/1747)
track eligibility and proof separately. The translation identity ledger
at `f4086968` ([`docs/tv-identity-ledger.json`](../docs/tv-identity-ledger.json))
records **3,008 identities** across both scopes. Each entry carries its
PC, ELF symbol-table section, symbol index and 18 membership bits.
The historical 633 had no identity list and remain unmeasured.
In the current inventory, **591** strict and **603** body candidates
lack receipts. The earlier archive had 706 candidates
and 609 proofs. At `1114eb18` (#1373), 584 of those proofs remained
strict and 25 were body-only. **987** strict and **1,064** body
candidates yielded **851** and **910** universal proofs respectively.
At `d116b91b` (#1499) all survived, with 412 strict and 441 body
additions. At `a74402b6` the strict count rose **1,263 → 1,953**
(+690) and the body count rose **1,351 → 2,165** (+814), with zero
identities lost in either scope. At `f4086968` the strict count rose
**1,953 → 2,229** (+276) and the body count rose **2,165 → 2,374**
(+209), with zero identities lost in either scope.

The [AxiomGate audit](../.klean/AxiomCheck.lean) at `f4086968` covers
**144 symbolic translation statements**. [Translation tests](../tests/binary/test_translation.py)
passed **21/21** with zero skipped in #1936, including **8** mutation
rejections and **4** constructive production witnesses. The loaded indirect call requires a
checked selector and a returning callee. Its fixed slot establishes
neither boot reachability nor stability under arbitrary writes.

#### Whole-function mutable-memory certificates

`66f74569` (PR #1237) certifies **127 unmodified functions** (91 Linux,
35 musl, 1 BusyBox) requiring real private writes, with 0 read-only
inflation, building on 385 private-object functions in PR #1125. This
is a separate whole-function property; it is not added to the
[Defined shared stores](../solver/Solver/Flow/DefinedStores.lean) row
above, which keeps its own honest count.

#### Recursive SCC termination and Linux indirect calls

The [SSA ledger](indirect-scc-ledger.json) at `bcfcf5a3` (#1908) records
**27 well-founded recursive SCCs** (19 Linux, 8 musl) and **19 full
block-tree bounds** (12 Linux, 7 musl). Restricting to symbols present
in linked images leaves **20** and **13** respectively. These universal
bounds concern the SSA control projection. The **4 concrete recursive
return executions** (3 Linux, 1 musl) each pop a child and return an outer
result for one input. Only the musl symbol is linked. Symbol presence
alone establishes no binary equivalence.

Default Linux resolves **431 / 2,835** indirect call sites. **392** have
ELF evidence (147 initializers and 245 installations). Relative to
`846cd34c` (#1685), closed step bounds rise from 16 to **87** (5.4×)
and closed read-only results from 14 to **80** (5.7×).

| Binding at `bcfcf5a3` | Resolved | Closed read-only | Closed steps | Own steps | Write frame | Resource frame |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Initializer | 147 | 79 | 84 | 114 | 79 | 85 |
| Installation | 245 | 0 | 0 | 245 | 0 | 0 |
| Symbolic only | 39 | 1 | 3 | 0 | 2 | 3 |
| Total | 431 | 80 | 87 | 359 | 81 | 88 |

`Relocation.Footprint` covers reachable direct imports for all **245**
installed callback sites. The write-footprint proofs cover ordinary
shared stores. Inline assembly remains opaque in this projection.
Each property must hold for every alternative. Own steps exclude nested
execution, assembly and device effects. The two frames are projections.
Static resolution leaves runtime receiver, reaching-store and interference
obligations open. Separate proofs cover six enclosing callers for each property.

#### Installed callback slots under peer writes

`5afc1c0b` (#2071) lifts counter schedules from `Runs` to
`InterleavedRuns`, in which peer steps change memory only outside a
protected frame while the owning CPU steps keep fetching from that
frame. `peer_interleaved` preserves the counter schedule and frame
agreement for arbitrary schedules, and `legacy_interleaved` recovers
the plain `Runs` conclusion by embedding. `PeerStep.dispatch` keeps a
checked field invariant and the loaded slot value across a peer write
disjoint from the slot.

The [runtime callback closure ledger](../docs/runtime-callback-closure-ledger.json)
at `5afc1c0b` records **245** `Field.Runtime.Closed` installation sites
over **12 distinct callees** and **2 fields** of `uart_port`:
`serial_out` at byte offset 32 (159 sites, 6 alternatives, step bound
12) and `serial_in` at byte offset 24 (86 sites, 6 alternatives, step
bound 12). The site set matches, exactly, the ELF-installation subset of
the [indirect SCC ledger](../docs/indirect-scc-ledger.json). Each
alternative names its linked PC and the file offset of the installer
immediate. These are universal prefix bounds for the selected
returning SSA invocation after a checked non-null installation: a
resumed call counts as one own step, and callee execution, assembly,
device activity and peer steps are excluded, so no termination claim
follows. Transitive ordinary SSA stores are confined to the named
globals; assembly templates remain separate opaque events. The
ledger's residual obligations — binding the extracted type, offset,
receiver, ABI, code and SSA to execution, and accounting for all
physical writers, aliases, remapping and torn writes — remain open,
and no caller-wide step bound, resource balance, boot reachability or
binary refinement claim is made. In particular, the `Closed steps`
and `Closed read-only` columns in the binding table above stay **0**
for installations: the closure here is conditional on a checked
installation, not an unconditional `ClosedForProperty` result.

The [peer-interference replay](../tests/resource/test_peer_interference.py)
at `5afc1c0b` passes **9/9**: six kernel-checked witnesses depend only
on `propext`, `Classical.choice` and `Quot.sound`, and seven
mutations are rejected by the Lean kernel (counter offset, partial
frame, shared byte, entry cost, missing installation, slot clobber
and SSA bound). The live cross-check against extracted IR and the
linked image runs only when `KLEAN_IR` and `VMLINUX` are set.

#### Ranked total correctness for portable musl string scans

`5f942f10` (#2069) adds `Solver.Core.MustReach`, an inductive
all-paths termination relation: a state succeeds either at a goal
state or when every successor does, with no fairness, fuel or
preferred-path premise. `CutpointSim.total` lifts per-cutpoint
`BlockSpec` obligations to `MustReach` by well-founded induction on
the cutpoint rank, and `CutpointCert.check_sound` lifts a Boolean
certificate check over a rule library to the same conclusion. Both
are universal over arbitrary start states and goals under their
stated premises.

The [bench](../tests/core/MustReachBench.lean) re-emits the two
portable musl function terms afresh from the repository extractor
and proves, for arbitrary `buf`, `len`, `base` and `flat64`:
`strlen_total` reaches `Returned len` with the caller frame
preserved, and `strchrnul_total` reaches the first match
(`Returned (base + i)`), under `LoadedInput` (a zero byte at `len`
and no zero before it) and `Fits`. The zero-needle case runs the
length scan and adds the base; the other case searches for the
first byte equal to the low byte of the needle. No termination
claim covers inputs outside those premises. The three checked
theorems (`loaded`, `strlen_total`, `strchrnul_total`) depend only
on `propext`, `Classical.choice` and `Quot.sound`.

The [replay](../tests/core/test_must_reach.py) passes **8/8**:
one universal axiom check and seven kernel rejections — removing the
NUL premise, increasing the scan rank, reversing a guard,
clobbering the caller frame, returning `n + 1`, reporting the last
match instead of the first, and dropping the progress premise of
`MustReach.of_step`.

#### Four-layer BusyBox replays

#1554, #1797 and #1620 establish **concrete fixed-input linked executions**.
They give no unbounded ∀ end-to-end guarantee.
The [linked replay](../usecases/busybox/scripts/closed_replay.py) at
`d270d80e` (#1797) gives **ClosedForProperty: 1 → 2** across distinct
descriptor bindings. Each row follows a single connected execution of
BusyBox 1.37.0 `echo`, musl 1.2.5 and Linux 7.4 from unmodified linked
ELF bytes under fixed initial conditions without interrupts.

| Execution and producer | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| `/dev/null`, 1,053 steps `e9e15772` | 1 | 1 | 1 | 1 |
| `/proc/self/comm`, 1,494 steps `d270d80e` | 1 | 1 | 1 | 1 |
| Both synchronous writes `d270d80e` | 2 | 2 | 2 | 2 |
| Separate asynchronous [TTY](../usecases/busybox/scripts/console.py) `7ae35b3e` | 1 | 1 | 1 | 0 |

- **Null write.** At `e9e15772` (#1620), `LinkedWrite.closed` and
  `LinkedWrite.nonempty` connect `echo_main`, allocation, musl `write`,
  Linux `vfs_write` and `null_fops.write` (`write_null`) through `SYSRET`,
  status 0, `free` and `_Exit(0)`. `LinkedWrite.Handoff.Bound` checks
  ELF target symbol binding for the `null_fops` slot and
  the `__x64_sys_exit_group` call against the
  kernel ELF and initial RAM, and execution performs the five-byte
  `call do_group_exit` with `RDI = 0`, one step
  past the 1,052-step stop at `5602f72f` (#1554).
- **Task name and exit.** At `d270d80e`, `LinkedWrite.closedOutput`
  follows `comm_write` into `_copy_from_user REP MOVSB`, reading `[10]`
  from user RAM. `__set_task_comm` changes `current->comm` from `"echo"`
  to `[10, 0, ...]` (15 trailing zeros). After `SYSRET`, `echo` observes
  count 1 and computes status 0. The path executes `do_group_exit(0)`
  and stops at `do_exit(0) + 0x148` after the store, with `PF_EXITING`,
  `SIGNAL_GROUP_EXIT`, `group_exit_code=0` and `task_exit_code=0`.
  Visibility ends in kernel RAM. A later proc read and teardown remain open.

[Closed replay tests](../usecases/busybox/ci/test_closed_replay.py) at
`e9e15772` pass **17/17** live checks with two positive executions and
**15/15** tamper rejections. The Lean kernel rejects 4 retained (null-write,
restore, status, exit) and 6 task-name mutations, and `Handoff.Bound`
rejects 5 named-target mutations (removed call, retargeted call,
masked slot, moved slot mapping, symbol evidence), all without OOM.
The separate [console tests](../usecases/busybox/ci/test_console.py)
retain the **9/9** fixture result at `e9e15772` with asynchronous closure **0**.

#### Comparable source lines for #1015

The [audit](consolidation-loc-audit.md) at `324db143` introduced the
[comparison](../scripts/check_consolidation_loc.py). Its 26 EndToEnd files
and 3,451 lines for the original eight checkers with hosts and Python
are historical. `53483070` (#1767) folded eight thin wrappers into shared
hosts (26 → 18). Running `python3 scripts/check_consolidation_loc.py`
at `5f942f10` gives the following overlapping scopes relative to the
18-hour baseline `ddef730c`. Reproduce with `--head 5f942f10`.

| Scope at `5f942f10` | Files | Physical lines | Delta | Reduction |
| --- | ---: | ---: | ---: | ---: |
| Direct `EndToEnd/*.lean` | 59 → 18 | 14,576 → 15,110 | +534 | −3.663557% |
| Recursive `Linked*.lean` | 35 → 22 | 8,157 → 11,068 | +2,911 | −35.68714% |
| Linked with ISA bridge and Python | 42 → 29 | 9,929 → 13,523 | +3,594 | −36.196999% |
| Original eight with hosts, Lean | 11 → 8 | 2,709 → 3,324 | +615 | −22.702104% |
| Original eight with hosts and Python | 12 → 9 | 3,365 → 4,226 | +861 | −25.586924% |
| Solver Lean | 417 → 294 | 94,199 → 94,164 | −35 | 0.037155% |
| Vendored eDieSeL | 122 → 0 | 23,548 → 0 | −23,548 | 100% externalized |
| Solver Lean excluding eDieSeL | 295 → 294 | 70,651 → 94,164 | +23,513 | −33.280491% |

**The 25% deletion target remains open.** The audit follows 16 relocated
sources (4,238 lines) into hosts now containing 5,254 lines. The totals
already include those hosts. `523a60f0` externalized the 23,548 baseline
eDieSeL lines. The 87-line saving with Python at `3a2c62e9` is already
included. File removals, moves and externalization earn no extra credit.

#### Linked inline assembly

For the canonical sequential effect at instruction entry, `c32d1e23`
(#1932) retains all 14,278 prior closed receipts and adds **896**
nonempty effects (403 invalid-opcode traps, 233 pause steps and 260
register-indexed BTS/BTR sites), on top of `aee449b2` (#1705),
which retained all 12,427 prior receipts and added **1,851** nonempty
effects. The [Linux report](../usecases/linux/SUBSYSTEM_REPORT.md)
reconciles every source prefix in the [subsystem table](#subsystem-totals).

| Checkpoint | Sites | LocallyCertified | PrivAsmTCB | Conditional | Nonempty | Empty barriers | Closed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `db1629b2` (#1266) | 22,069 | 21,735 | 334 | 15,818 | 6,419 | 4,313 | 10,732 |
| `512e2b74` (#1430) | 22,069 | 21,769 | 300 | 15,818 | 8,114 | 4,313 | 12,427 |
| `aee449b2` (#1705) | 22,069 | 21,820 | 249 | 17,086 | 9,965 | 4,313 | 14,278 |
| `c32d1e23` (#1932) | 22,069 | 21,851 | 218 | 17,722 | 10,861 | 4,313 | 15,174 |

At `c32d1e23`, **10,861 + 4,313 = 15,174 / 22,069 (68.76%)**.
The byte-exact [linked ledger](../usecases/linux/inline-linked.jsonl)
records 10,861 nonempty sites across **28 families** and 4,313 empty
barriers. The [residual ledger](../usecases/linux/inline-residual.jsonl)
classifies all 218 outstanding sites.
The [nonempty families](../usecases/linux/SUBSYSTEM_REPORT.md#nonempty-linked-families)
count instruction addresses. Empty barriers count zero-length cuts.
The conditional tier includes 15,818 direct proofs, 1,268 linked call
transfers, 403 invalid-opcode traps and 233 pause steps. Callee
execution and concurrent atomicity remain separate.
**21,851 + 218 = 22,069**. The 218 remaining sites have
**0 unclassified** across [14 semantic responsibilities](../usecases/linux/SUBSYSTEM_REPORT.md#local-certificates-and-residual-responsibilities).
Their primary debts are 122 ISA, 67 control-flow, 11 device, 10 privilege
and 8 interrupt obligations.

### Linked executable memory preservation

The minimal `vmlinux` has SHA-256
`b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b`.
Its 16,490 nonempty function symbols describe 16,435 distinct pairs of
virtual address and size. Aliases at the same range count once. The
[sweep](../solver/isa/linked.py) at `dd9a8de7` closed **3,053** ranges for sequential
memory preservation through the first RET or unconditional direct JMP.
This retains all 1,833 ranges from `a871cf8` and adds 422 straight-line
ranges, 697 with conditional branches and 101 that transfer before the
symbol ends. The last group has no earlier conditional branch, so the
property covers the prefix through that transfer. Its receipts record the
symbol size as `extent`, and replays bound to a whole symbol skip them.
Of the remaining 13,382 ranges, 512 lacked a complete proposal ending in a
supported transfer. Lean rejected 12,870 proposals, including unsupported
instructions, unresolved conditional edges and windows outside executable
segments.

| Replay path | Closed ranges |
| --- | ---: |
| Straight line ending in a near return `dd9a8de7` | 1,114 |
| Straight line ending in a direct jump `dd9a8de7` | 1,242 |
| Conditional control flow `dd9a8de7` | 697 |

Of the straight-line ranges, 924 returning and 998 jumping ranges contain
work before the transfer beyond ENDBR64. The conditional ranges contain
2,549 conditional jumps. Of these ranges, 241 contain a backward or
self edge and 596 contain multiple RET or JMP instructions. These counts
describe the decoded graph. A particular execution may visit only part of it.

GNU `readelf` supplies the inventory and `objdump` proposes instruction
lengths. Lean parses the ELF64 program headers with `Machine.Image`,
requires one executable file-backed segment via `Jit.Elf.backed` and
checks each window against loaded memory. The driver compares those bytes
with the disassembly. The kernel checks each literal address, byte list
and partition with `LinkedBlock.replay` or
[`LinkedGraph.replay`](../solver/Solver/Certificate/LinkedGraph.lean).
The file digest and symbol inventory are external provenance. The loader
theorem applies to any parsed image with the recorded window.

Each proof starts a live CPU at that address with the window copied over
arbitrary x86 memory. Data, stack and instruction fetches use that same
store. A failed decode would allow arbitrary changes. The invariant
excludes that case, and `ContractSatisfied` proves every step preserves
the store and its flat byte projection. `ForwardSim` relates concrete
fetches to the fixed instructions. Straight-line execution takes the
recorded number of steps. For short and near Jcc, both the fall-through
and the taken target must be instruction boundaries inside the range.
Every finite execution has a matching graph trace. Every reachable
nonterminal state can step, even on a cycle. Termination remains open.
Each receipt has an empty residual list and passes the axiom audit.

`LinkedBlock.Closed.bounded` gives each straight-line range a step bound on
the selected processor without interference. Execution from the entry
retires at most the recorded instruction count and can step exactly until
it reaches that count. `LinkedGraph.Receipt.bounded` gives the same upper
bound to conditional ranges whose successors all lie at higher addresses,
which can step until they exit. The bound covers 2,356 straight-line and 456
conditional ranges, at most 219 instructions in this build. Conditional
ranges with a backward or self edge receive no bound.

The first-transfer check ends at the first RET or unconditional direct JMP, including
a possible terminal fault. The destination has no implied contract.
This sequential result excludes concurrent interference, translation,
runtime patching, boot reachability, successful return and source
correspondence. No SSA or inline site receives credit from a matching name.

The separate `range_bound` check covers 80 whole symbols containing internal
direct jumps, out of 6,906 proposed partitions with such jumps. Lean checks
the executable mapping, symbol extent and instruction bytes. From the entry,
each ordinary successor, both conditional successors and every internal
direct jump must reach a checked boundary with a smaller positive rank.
A zero rank can only occur off the entry path. The selected processor
preserves the loaded store and can step until RET or an out-of-range JMP,
including possible terminal faults. The largest entry rank is 55. The same
sequential execution limits apply.

Of these 80 ranges, 26 lacked a first-transfer bound, 51 had a conditional
graph bound and three had a prefix bound. The counts overlap. A separate
traversal of LLVM disassembly found 125 internal jumps reachable from the
entry across 77 ranges, including backward jumps in 22 ranges. The other
three contain internal jumps only outside the entry path. This traversal
counts graph paths without testing flag feasibility.

### Store range execution

Every range with a [scalar store footprint](../solver/Solver/EndToEnd/LinkedWrites.lean)
also has a [`LinkedWrites.Bounded`](../solver/Solver/EndToEnd/LinkedWrites.lean)
theorem, **414** on the minimal image. The longest has 66 instructions. From a
live entry and for each `k` up to the recorded count, the selected processor
has exactly one execution of `k` steps. It preserves bytes outside the spans of
those `k` instructions and, below the count, stops on the `k`-th recorded
boundary. Fetch reads the loaded ELF bytes. The count ends at the first RET or
unconditional direct JMP. Execution after that transfer, terminal faults,
interference and the other processors remain open.

The shared decoder also reads the byte and one-bit or `CL` shift and rotate
forms, byte `INC`/`DEC`, `POPCNT`, `TZCNT`, `LZCNT` and the `66`
operand-size prefix into this fragment. On the same image the first-transfer
check now accepts **3,142** ranges, 89 more than the sweep above: 37 use the
operand-size prefix, 32 a bit count, 20 a byte shift or rotate and 6 a byte
increment or decrement (a range may use more than one). All 3,142 first-transfer
receipts passed the Lean kernel check and axiom audit. Memory destinations
remain rejected. The other linked rows were not swept again and keep their
recorded counts.

### Writes from direct call continuations

Of 48,056 distinct direct CALL addresses proposed by GNU objdump on the
minimal linked `vmlinux` (SHA-256
`b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b`),
**1,300** closed across 1,175 enclosing function ranges (replayed with this
property added to `8ff5d597`). The continuations
contain 2,371 writes. They end at RET in 603 cases and direct JMP in 697,
with at most 71 instructions from resumption through the transfer. Counts
are by call site, including sites inside functions whose entry paths remain
open. Aliases count once. An independent LLVM disassembly gives the same
bytes for every call and continuation instruction of the closed sites.

[Continuation.replay](../solver/Solver/EndToEnd/LinkedWrites.lean) checks
the enclosing ELF symbol and fetches the call and continuation from the same
executable mapping. A live CALL saves exactly the start address of the
checked continuation. From any live state at that address, the selected
processor has one execution for each prefix length up to the transfer.
Bytes outside the dynamic footprint of each prefix keep their values at
resumption. Instruction fetch uses immutable text and data accesses use the
sequential virtual store. The result does not establish that the call is
reachable, that its callee returns or preserves any state, or that the final
transfer succeeds.

The sweep found 163 sites outside sized functions, 33,805 without a
straight path to a supported exit inside the symbol and 1,042 without a
matching executable mapping or symbol binding. Of the 13,046 remaining
proposals, 11,746 lacked an accepted plan with at least one write.
The default linked sweep includes `continuation_writes`. To replay only this
property in a fresh output directory, run

```sh
.lake/build/bin/klean-solve linked "$BUILD/vmlinux" --continuation-writes --work-dir "$WORK/resumed"
```

The SHA-256 of `continuation-writes.jsonl` is
`48497422692c203f050d269c923ab37d17214b235377527b1872c6af83408ab8`.

### Direct CALL round trips through scalar leaves

Of 48,056 direct CALL addresses (opcode `E8`) proposed by GNU objdump on the
minimal linked `vmlinux` (SHA-256
`b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b`),
**2,455** closed, reaching 492 distinct callees. Of these, 767 sites reach 162
callees that contain a branch or jump. The proposed callee instructions total
23,988 summed over sites, at most 168 per site.

[LinkedRoundTrip.replay](../solver/Solver/EndToEnd/LinkedRoundTrip.lean)
binds the computed target to a sized ELF64 function symbol and reads the
call, the callee instructions and the resumed window from one executable
segment. The callee is register-only scalar code that leaves RSP alone.
Conditional branches and direct jumps must lead to a checked instruction at a
higher address inside the symbol, so loops are refused. From any live state at
the site, the sequential linked machine has a run of CALL, callee path and RET,
at most one step longer than the symbol size in bytes, and every run of the
same length ends in the same state. It ends at the address after the CALL with
RSP restored, the pushed word still in its slot, CALL's push as the only data
write and a decodable instruction at the resumed address. The resumed
instruction is not executed. The result does not establish that the site is
reachable, that loads in the callee do not fault, or anything under
interrupts or other processors, and it does not constrain the values the
callee computes.

Of the other sites, 43,085 have a callee that the proposer cannot keep inside
this fragment, 279 have no single executable segment for both ends, 70 have no
unique sized entry and 2,167 proposals fail the Lean predicate. To replay only
this property in a fresh output directory, run

```sh
.lake/build/bin/klean-solve linked "$BUILD/vmlinux" --round-trips --work-dir "$WORK/round-trips"
```

The SHA-256 of `round-trips.jsonl` is
`7fb127549637b9eaec74e7399720c3e3d60f3646400bcfc4c36de6886fe13c25`.

### Write exclusion through external conditional transfers

On the same minimal image, 249 distinct source ranges contain a proposed
external Jcc. The `conditional_write_exclusion` sweep closed **107 additional
ranges** from symbol entry through RET, direct JMP or a taken external Jcc.
Their 884 instructions include 16 short and 113 near external branches.
The ranges in `conditional-write-exclusion.jsonl` share no entry addresses
with the 3,053 first-transfer receipts above.

[`LinkedExit.exclusion`](../solver/Solver/EndToEnd/LinkedRange.lean) checks
the full function extent and bytes against an executable ELF mapping.
The [graph](../solver/Solver/Certificate/LinkedGraph.lean) requires a decoded
boundary for fall-through and every in-range target. It checks that the
taken target is canonical and uses the retired RIP to decide whether the
branch left the symbol. Every live state can step and every step preserves
memory. This does not establish termination, branch reachability or any
behavior after the transfer. The separate edge check below starts at the
branch and requires a destination fetch.

### External conditional destinations

The minimal image has **544** proposed external conditional edges.
Lean verified **461** from 171 source ranges to 358 distinct entries.
Short branches account for 25 positive and 3 negative displacements.
Near branches account for 322 positive and 111 negative displacements.
The other 83 edges lack a checked partition of the entire source function.

The `conditional_targets` report counts each pair of branch and destination
addresses once. Aliases with the same address and extent share a receipt. The
ledger `conditional-targets.jsonl` records the source and target names,
instruction bytes, displacement, theorem and index within its batch.
Different extents proposed for the same destination remain open.

[`LinkedExit`](../solver/Solver/EndToEnd/LinkedRange.lean) checks both
function symbols and the complete source partition against one ELF64 file.
Each proposed Jcc must occur at a decoded boundary. For a live CPU at that
boundary with the condition true, the byte machine and lifted graph take
the same step. RIP advances by the instruction length plus the sign-extended
rel8 or rel32 displacement. Its canonical result must equal the proposed
entry outside the source extent. The first instruction there must decode
in full within the destination symbol and the file-backed part of an
executable load segment. Its bytes are fetched from the resulting state.

The property stops before executing the destination. It gives no credit
for source write exclusion, reachability of the branch, address translation
or destination behavior.

### Internal direct jumps

The minimal image has **27,318** distinct direct jumps whose destination
lies in the same sized function symbol. Lean verified **25,710**, of which
9,399 do not move forward. Another 112 failed the candidate check and 1,496
had no source symbol bound to an executable load segment. Only **3** of the
27,318 destinations are conditional branches, and all 3 have both successor
instructions checked.

[`LinkedExit.Jump`](../solver/Solver/EndToEnd/LinkedRange.lean) binds both
instruction windows to one ELF64 function symbol and executable segment,
with canonical first and last bytes. For a live CPU at the jump, the byte
machine and lifted graph take two steps: the jump, then the destination
instruction on the resulting state. `LinkedExit.Fork` adds that the flags at
the jump select the taken or fall-through address, where the CPU is still
live and a complete instruction in the same symbol is present. Neither
successor is executed.

The `internal_jumps` and `jump_branches` reports write
`InternalJumps.jsonl` and `JumpBranches.jsonl`. The counts come from running
those two parts of the linked sweep on the minimal image. The property gives
no credit for reachability of the jump, termination, address translation or
safety of the rest of the function. Instructions between a destination and a
later conditional branch are not covered.

### Linked scalar store footprints

The same executable yielded **414** straight-line ranges with scalar or
stack writes through the first RET or direct JMP, 316 ending in RET and 98 in
a direct JMP. Of these, 381 cover the whole symbol and 33 stop before it ends.
A shorter receipt records the symbol size as `extent`, and its theorem says
nothing about the bytes after the transfer.

The 3,177 instructions include 1,012 stores (57 byte, 30 word, 216 doubleword
and 709 quadword). There are 219 ranges with multiple stores. PUSH reads
its operand before decrementing the stack pointer and writes at the new
address. A register POP reads the current store without writing memory.
Arithmetic and logic updates read the destination from the current store.
ADC and SBB use the incoming carry, and SETcc writes one byte. CMP and TEST
contribute no writes. Memory-destination POP and LOCK-prefixed updates
remain outside this check.

[LinkedWrites.replay](../solver/Solver/EndToEnd/LinkedWrites.lean) checks
the symbol size, executable mapping and every checked byte against the ELF
literal. The shared decoder must lift the entire partition to the proposed
instruction chain. From a live CPU at entry, the proof constructs a trace
through the terminal instruction on the byte machine. The step contract
gives each store's address, width and value from the state at that step.
All bytes outside the accumulated spans retain their initial values.
Overlapping writes count separately, even when the stored value is unchanged.

Instruction fetch uses the immutable load image at link addresses. Data
and return-stack operands use the CPU's total virtual store. The property
does not establish permissions, text and data coherence, stack balance,
successful return, destination behavior, boot reachability or source equivalence.

### Linked entry stack allocation

The `--saves` replay found 1,965 entry prefixes with optional ENDBR64,
one or more non-RSP register pushes and an immediate positive subtraction
from RSP. Of these, 112 lacked a file-backed executable load window.
The other **1,853** entries cover **9,323** saved words. They include
1,623 short and 230 long immediate encodings. These entries overlap other
properties and do not increase the counts through a transfer.

[LinkedAllocation.batch](../solver/Solver/EndToEnd/LinkedWrites.lean)
checks the exact ELF64 function extent, loaded prefix bytes and decoded
instructions. From a live entry CPU, the sequential machine executes the
prefix to a live endpoint. With `n` pushes and reservation `a`, RSP falls
by `8*n + a` modulo 2^64. The last pushed value is readable at final RSP
plus `a`, with earlier entry values at successive eight-byte offsets.
All bytes outside those slots retain their entry values, including the
reserved space. The step contract permits at most a quadword push below
the current RSP. Instruction fetch uses immutable physical text and the
stack uses local ISA memory. The proof ends immediately after SUB and
does not establish stack mapping, interference safety or a return.

`allocated.jsonl` records register order, written and reserved byte counts
and the theorem in `Allocated.lean`. Its SHA-256 is
`c0a06423218606410c1f1906d7c9b2fe5cf73d07edcaaa2f1460bee0d5c1a524`.

### Selected CPU write exclusion under interference

The [interleaved replay](../solver/Solver/EndToEnd/LinkedInterleave.lean)
checks **2,842** ranges on the same executable. The earlier straight-line
result applies to 2,206 of them. The new graph proof also covers 636
conditional ranges, including 204 with backward or self edges. These are the
sequential row's ranges except the 101 prefixes, which have no receipt bound
to the whole symbol. Each counts once per property.

Lean checks the complete ELF literal, executable symbol extent and virtual
load map, then starts execution in the loaded store. All 21,204 instruction
spans (74,110 bytes) were also checked against LLVM disassembly. For every
finite interleaving, the graph reproduces the trace and final state.
Until the first RET or direct JMP the selected CPU can take another step.
Each selected step preserves memory, including the terminal step.

Outside steps may write data and change flags and registers. They must
preserve RIP, control, liveness and every graph instruction window, and
keep shared memory coherent with the ISA store. A back edge can revisit
earlier bytes. `LinkedGraph.keeps_poke` proves that a byte store outside
all windows is permitted. The result closes this restricted property only.
It leaves actual handler
behavior, runtime patching, address translation and boot reachability open.

For straight-line ranges, `LinkedBlock.Mixed` also records whether each
transition belongs to the selected CPU, since both kinds carry the same
label. `LinkedBlock.SelectedBounded` bounds the selected steps by the
instruction count of the recorded partition for any number of outside steps.
Below that count the selected CPU can still step; at that count it cannot.
Lean checked **2,356** such bounds on the same executable, up to 219
instructions, including 101 prefixes that end before their symbol does.
Conditional graphs have no such bound. The theorem does not say that the
selected CPU is ever scheduled and bounds neither outside steps nor elapsed
time.

### Linked preemption counter preservation

The [counter replay](../solver/flow/linked_resource.py) closed **982** distinct
ranges in the minimal executable, covering 3,900 instruction spans and
13,223 bytes. Two ranges contain conditional branches. The replay selects
unambiguous names shared by the ELF inventory and the
[counter pack](../tests/resource/preempt.toml) analysis of the 16,979 emitted
functions. Each candidate has a single
returning resource block, no actions or assumed callees, and zero entry
requirement, peak and net change. Aliases count once. These results use a
different property and unit from the source Flow row.

Lean checks the complete function symbol and executable load window again.
The [binding proof](../solver/Solver/EndToEnd/LinkedInterleave.lean)
projects each selected instruction onto the checked resource stack.
Intermediate steps leave it unchanged and RET pops it. Every 32-bit word
in the entry store is covered, including a counter at any fixed per-CPU
address. The [Iris proof](../solver/Solver/Iris/Adequacy.lean) derives
valid ownership for every split of that word and restores the caller's
share and the original word on return. After interference the guarantee
restarts from the current word. Other CPUs may have changed it.

The proof covers sequential execution at link addresses. It provides no
termination or compiler correspondence guarantee. Functions with counter
updates, calls or tail jumps receive no credit here. The replay proof
SHA-256 is `c54a93eae95079d92eb15e475ac8aa5e481eba06e212d81df5f134e75f2f3f79`.

To reproduce with the sweep's emitted IR and the linked replay's proposals,
run the following after building the libraries.

```sh
python3 solver/flow/linked_resource.py "$BUILD/vmlinux" \
  --ir "$WORK/sweep/ir" --pack tests/resource/preempt.toml --resource pinned \
  --ledger "$WORK/binary/interleaved.jsonl" --work "$WORK/counter"
```

### Linked scalar port exchanges

The same image has 337 distinct scalar IN or OUT addresses proposed by
GNU objdump. Lean checked 319 executable windows, covering 88 inputs
and 231 outputs. Of these, 202 use DX and 117 use an immediate port.
The other 18 lie in a writable PT_LOAD without execute permission.
They remain open pending evidence of the runtime mapping.

[LinkedPort.replay](../solver/Solver/Certificate/LinkedPort.lean) checks
the literal bytes at each address and their encoding. Its loader theorem
applies to every matching ELF projection with relocations disjoint from
executable text. Starting with a live kernel CPU at that address, a
retirement is possible exactly when the selected register bank accepts
the request through `Bus.issue`. The proof covers the visible event,
accumulator update, instruction pointer, flags, memory preservation and
validity of the bank and posted queue. It quantifies over register banks.
A blocked request cannot retire. The result gives no device progress,
physical output, fault handling, boot reachability or source binding
guarantee. External device conformance remains a `deviceSpec` obligation.

### Polled byte output

The minimal image has 111 distinct byte OUT via DX addresses, all already
counted in the scalar row. In the same executable segment Lean found
34 byte IN via DX addresses and 24 TEST AL / backward JE pairs. Two pairs
use the ready mask from the [serial regression](../tests/boot/serial_trace.lean).
The receipt quantifies over all choices from these sets. It counts each
output address once, regardless of the number of possible combinations.

The polling driver supplies the entry PCs, port arguments and payload.
For a live supervisor CPU with an empty posted queue, the checked
instructions sample the status port, branch on the masked AL byte and
write one byte on fall-through. Every finite sample sequence has a run.
Every run emits exactly the payload prefix selected by the number of ready
samples. Enough ready samples give the entire payload. The observation
ends at the synchronous bus. This does not establish a path between
fragments in the original program, timeout behavior, device progress,
physical delivery or additional whole-function or inline assembly coverage.

### Linked data slots and target execution

The [pointer sweep](../solver/isa/pointers.py) scans every eight-byte aligned
word in allocated, non-executable PROGBITS sections of the same fixed-address
ELF. It proposes each distinct slot whose little-endian value matches a
sized function entry. This finds 4,193 slots. Of these, 247 lack an
executable file-backed destination window and two lack ENDBR64.

For **3,944 slots at 2,953 distinct targets**, Lean checks the load map and
bytes against a literal of the entire file. The [file reader](../solver/Solver/Certificate/LoadMap.lean)
supplies a tree of numeric literals. Lean reduces individual reads through
[Artifact](../solver/Solver/Binary/Artifact.lean) and checks the shared
virtual-address loader. The slot load selects RIP in the same
store that serves data, instruction fetch and stack reads. The first step
must advance RIP by four and preserve the rest of the CPU and memory.
A frame proof keeps the slot value fixed in every reachable state.

For **1,093 of those slots at 783 targets**, Lean checks a defined function
symbol, its executable section, entry address and exact extent in the file.
Lean selects the execution proof from the bytes and partition. The
straight-line checker proves completion for 597 slots ending in a near
return and 393 ending in a direct jump. The graph checker covers 103
slots at 71 conditional targets. Every finite execution preserves memory
and the slot value and has a matching path in the lifted graph. Every
reachable running state can step. Twenty slots lead to graphs with a
backward or self edge. These proofs leave termination open.

Across both paths, 960 slots lead to work beyond ENDBR64 and the transfer.
The remaining 2,851 landing proofs give no credit for body execution.
The 783 targets overlap the linked range inventory. The slot counts use
the decoder at `169aee8`.

For **1,099 slots at 784 targets**, Lean also checks a fair exit under
interference. These are the slots whose graph is accepted and has only
forward edges. Between selected instructions, other processors may change data,
including the slot, and registers, while preserving RIP, liveness and every
instruction window. The slot must name the destination when the transfer reads
it, not afterwards. Every run that is weakly fair to the selected CPU takes the
transfer leaving the range, and such a run exists. The claim does not say where
a return goes. This measurement used the current decoder, which closes write
exclusion for 1,121 slots on the same image.

Candidate enumeration and alias names are external. A matching word may be data
that no caller uses. The proof starts at the selected entry and covers
sequential execution at link-time addresses. It establishes neither the
dispatching call site nor runtime relocation, patching, hardware branch
tracking, successful return or boot reachability.

### Function addresses moved into registers

`linked.py --addresses` takes MOVABS and sign-extending MOV instructions
whose immediate names executable file-backed bytes. It finds 10,595 sites
in the minimal executable. Of these, 7,621 name an address that is not a
sized function entry. Another 2,129 sit in `.init.text` or `.exit.text`,
which this file maps without execute permission.

For **845 sites naming 509 distinct entries**, Lean checks the function
symbol, the instruction bytes and the first instruction at the entry against
the same loaded image. The [MOV proof](../solver/Solver/Certificate/LinkedPointer.lean)
shows that the only step from the site leaves the entry address in the
register and preserves memory, and that fetching through the register yields
bytes that decode. The counts are instruction sites. They are neither call
sites nor whole functions.

The claim assumes that execution is at the site. It does not show that the
site is reached, that the register is later used as a call target, or that
the entry instruction executes. Relocation and runtime patching are outside it.

### Indirect calls at linked instruction sites

`linked.py --indirect-calls` takes every near CALL through a register or
memory operand in the disassembly. A prefix that the disassembler prints on a
row of its own stays part of its instruction, so a site starts at the first
byte. Sites the checked decoder refuses, and sites with a noncanonical
instruction byte, are counted as unchecked. For each checked one Lean binds the instruction
bytes to a file-backed executable load segment of a little-endian x86-64
ELF64 file, loaded at its link-time addresses, checks that each instruction
byte has a canonical address, and proves the
[single step](../solver/Solver/Binary/IndirectCall.lean): the destination
is the operand value read before the push, the continuation is saved at
`RSP - 8`, no other memory byte or general register changes, and a
noncanonical destination halts instead. All four tiers refer to this one-step
property of the sequential model, including the modeled halt.

| Executable and operand | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Minimal `vmlinux`, register | 1,039 | 992 | 992 | 992 |
| Minimal `vmlinux`, memory | 1,154 | 1,072 | 1,072 | 1,072 |
| Static BusyBox, register | 194 | 194 | 194 | 194 |
| Static BusyBox, memory | 152 | 152 | 152 | 152 |

The measured files have these SHA-256 digests:

```text
vmlinux  b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b
busybox  7ae95c260622412ceba6eb9f45d68f616cdc091a1d71d6c0a08b5875bb2c31dd
```

The 129 unchecked `vmlinux` sites (47 register, 82 memory) are in a segment that the file maps without
execute permission. The counts are instruction sites, not functions. The
claim assumes that execution is at the site with the file loaded. It does not
show that the site is reached, that the destination is a function entry, or
anything about the callee or its return. Operand and stack address
canonicity, page permissions, faults and delivery of the fault for a
noncanonical destination are not modeled, and relocation and runtime patching
are outside the claim.

```sh
python3 solver/isa/linked.py "$BUILD/vmlinux" --indirect-calls --work-dir "$WORK/indirect"
python3 solver/isa/linked.py "$BUSYBOX" --indirect-calls --work-dir "$WORK/indirect-busybox"
```

### Instruction fetch from physical memory

The 1,833 translated ranges in the table record the earlier measurement
of fetch and write exclusion. The stronger prefix row supersedes that
measurement on the same executable.

The [translated replay](../solver/Solver/EndToEnd/TranslatedBlock.lean)
closed all **2,206** straight-line ranges spanning a full symbol, covering
8,542 instruction spans and 32,370 bytes. Every range has distinct physical
and virtual addresses. Three cross a 4 KiB boundary. At the time of that
run it excluded 636 conditional graphs, 101 prefixes that end before the
symbol does, and 13,492 ranges without a flat proof.
The SHA-256 of `translated.jsonl` is
`4c01f598f91cc73fa94fa01740f8d4f79484e016229fcd8a0ec6bc93387b888c`.

Lean embeds the ELF file once as a balanced tree of natural number literals
and checks the virtual and physical load maps. For each range it checks a function
symbol in an allocated executable section, the exact extent, and the common
file offset of the executable windows in both load maps.
The disassembler supplies only proposed instruction boundaries.
The external SHA-256 identifies the input file. Symbol names are labels.

Each receipt constructs a byte-granular page table for that range and an
empty TLB. It also covers every fixed page table and initial TLB whose
effective translations reach the same physical bytes. Fetches use cached
hits first, walk on misses and retain fills across instructions. A stale
hit can change the fetched bytes. The contract excludes failed fetches,
decode failures and writes through the terminal instruction. A forward
simulation gives the same final ISA state as the lifted sequence. Admissible
physical relocation writes outside the window preserve this result.

Data and stack operands still use the total virtual ISA store. The result
does not establish the boot-time page tables, execute permissions, data
translation, successful return, concurrent safety or source correspondence.

### Translated execution prefixes

The same **2,206** ranges closed for prefix progress and TLB contents.
The longest has 21 instructions. Of these ranges, 1,851 contain work
before the final transfer beyond an optional ENDBR64.

Each straight-line [translated receipt](../solver/Solver/EndToEnd/TranslatedBlock.lean)
proves `Prefixes` for **every** finite path from entry. After `k` steps the
remaining instructions are the checked partition with its first `k` spans
removed. The invocation can step exactly while `k` is less than the span
count. This includes the last RET or direct JMP even if it faults.

The selected CPU's byte-granular TLB maps each byte of those first `k`
spans to its corresponding physical load address. Every other entry keeps
its initial value, including entries for instructions yet to execute.
A warm hit can override a page-table walk. The initial effective translations
must cover the window, and the proof also constructs a cold start. Disjoint
admissible relocation writes preserve the result.

These ranges overlap the flat and translated write-exclusion counts.
The prefix result excludes conditional graphs, interference, data translation
and execution at the transfer destination.

### Interrupt admission across a linked flag update

The [sweep](../solver/isa/shadow.py) found 301 CLI and 375 STI addresses
in this image. Lean closed 277 CLI and 339 STI windows. Each window
includes the next instruction. Of the 60 open proposals, 39 lacked a
single executable file-backed segment, 20 needed other successor
semantics, including locked operations, and one is followed by HLT and
has the separate receipt below.

GNU objdump proposes boundaries. The kernel checks the full ELF literal
with `Binary.Artifact`, checks the executable mapping and both fetches,
and lifts the successor with `Binary.BlockLift`. LLVM disassembly agreed
on both instructions for every receipt. Each theorem starts a live CPU
in kernel mode at the proposed address with an empty local service stack.

CLI blocks maskable delivery. STI creates a one-instruction shadow only
when IF was clear. If IF was already set, the controller may immediately
deliver a selected request. During a blocked interval, every finite
interleaving of controller steps and memory events preserving the next
instruction leaves that CPU unchanged. Requests can still arrive. A
pending request routed only to that CPU stays pending. After the next
ordinary ISA step, the admission test again uses IF, routing, masks and
priority without a shadow.

This property uses link-time addresses and local ISA data. It does not
establish instruction reachability from boot, data coherence, successful
retirement on hardware, fault handling, runtime text patching, eventual
delivery or software preemption balance. It gives no source-site credit.

### Wake-up across linked STI and HLT

The same sweep lists adjacent `fb f4` bytes separately. Its one pair is at
`0xffffffff81300be4`. The kernel checks both bytes against the load map.
Each theorem starts a running CPU in kernel mode with IF clear and an empty
local service stack, and assumes that the raised request wins arbitration.
There is a run which issues STI, raises the request, issues HLT, sleeps and
delivers the request, saving the address after HLT. After STI, every finite
sequence of controller steps leaves that CPU unchanged and keeps a pending
request routed only to it. This sequence does not include memory events.
The receipt covers no handler, eventual delivery, reachability from boot,
NMI or virtualization.

### Defined branch and switch selectors

[Dispatch.verified](../solver/Solver/Flow/Dispatch.lean) proves that
whenever the selected CPU reaches a conditional branch or switch with
no instructions left in the block, the selector evaluates to a word.
The theorem starts at `Effect.enter` with one word per parameter. It covers
every reachable state of `Hardware.machine` for arbitrary platform, device,
address binding and CPU, including other CPU steps and raw hardware steps.

Of 16,979 extracted functions, 11,896 contain at least one conditional
branch or switch. The 1,973 certified functions span 414 translation units,
9,744 blocks, 4,045 conditional branches and 190 switches. In 460 functions
the proof needs register facts on entry to a non-entry block. Counts
refer to syntax in the certified bodies, without assuming every block runs.

The [search](../usecases/linux/scripts/dispatch.py) propagates register
requirements backwards to a fixed point. Lean checks parameter bindings,
each instruction and every outgoing edge, including back edges, against
the emitted function. An overwrite drops the old fact unless the new
value is proved concrete. The sweep skips bodies with inline assembly,
unsupported transfers or unresolved aggregate offsets. It gives no credit for
branches whose selectors depend on an intrinsic without a scalar evaluator. Selectors that depend on a callee's result are conditional
on [the call-result contract](#selectors-over-callee-results).

`View.frameLift_sound` lifts the register invariant to the selected CPU.
For 1,676 functions, `AllAssumptionsHold` retains a `softwareContract` requiring
`ContractSatisfied` for defined load results. On a reachable step that
resumes execution after a named load, the destination register must hold
a word. This covers both private and shared loads. The other 297 functions
have an empty residual list in that search. `Verified.discharge` consumes the exact
selector contract for the same machine, entry and CPU while retaining
the load premise when needed and the caller's remaining obligations.

Closure here concerns only selector definedness on the emitted SSA.
The proof allows earlier faults and does not establish termination,
correct lowering of the source, or correspondence to linked instruction
bytes. **Zero functions are closed for this property on the linked kernel.**
Function counts for different properties can overlap.

| Selector definedness by scope | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| mm `10802b1b` | 1,680 | 194 | 194 | 30 |
| fs `10802b1b` | 2,224 | 231 | 231 | 33 |
| ipc `10802b1b` | 0 | 0 | 0 | 0 |
| kernel/locking `10802b1b` | 138 | 14 | 14 | 1 |
| kernel/sched `10802b1b` | 672 | 88 | 88 | 9 |
| drivers `10802b1b` | 2,386 | 361 | 361 | 44 |
| net `10802b1b` | 0 | 0 | 0 | 0 |
| crypto `10802b1b` | 0 | 0 | 0 | 0 |
| kernel/bpf `10802b1b` | 2,544 | 280 | 280 | 72 |
| Other `10802b1b` | 7,335 | 805 | 805 | 108 |
| Total (earlier search) `10802b1b` | 16,979 | 1,973 | 1,973 | 297 |

#### Casts, addresses, allocations and shifts

The selector search follows `ptrtoint` and `inttoptr` over integral 64-bit
pointers, which the extractor emits as integer casts. It also follows `gep`,
`alloca` and shifts by a literal below the width without an `exact`, `nsw`
or `nuw` flag. A `gep` needs a word for its base and every index.

A replay over the emitted functions of the minimal build had the kernel accept
all 1,973 proposals, 243 more than the 1,730 of the previous search, with
29 more closed. The replay skipped the inventory identity check of the full
sweep. The tables here use its counts. The consolidated count at the
top of this file is **2,813** certified / **400** closed, from the
later replay in
[Selector load dependencies and guarded store payloads](#selector-load-dependencies-and-guarded-store-payloads);
the 1,973 / 297 figures above describe the earlier search.

#### Scalar intrinsics

`Dispatch.scalarResult` tracks a direct scalar intrinsic when its arguments
are known words and `ScalarOp.preservesWords` holds. On successful evaluation
the destination contains a word. This covers population counts, bit and byte
reversals, funnel shifts, integer minima and maxima, and saturating arithmetic.
The rule excludes `abs`, `ctlz` and `cttz`, which can produce poison.

A separate Linux 7.4 `minimal-boot` replay with Clang 19.1.7 used 773 IR
files and 16,979 functions. With the inventory checks enabled, Lean accepted
all 1,973 previous certificates and 16 more. The closed count rose from
297 to 298. The other 15 additions still require defined load results.

This replay used a different configuration from the reference build, so the
tables retain their earlier counts. Its configuration SHA-256 was
`c474203f1453ca8ce1ccafae3e72f66052110172be3afcf7b6576a77b3ae17bb`
and its IR map SHA-256 was
`7d699d2d96db3d3b1030eab7fcaf980ed0469a04e9836130bd973604e70c7f65`.

#### Functions that make calls

The hardware machine has no response for an external call.
[Dispatch.verifiedReturning](../solver/Solver/Flow/Dispatch.lean) proves
the same property with a return step for every direct or indirect external call.
The callee may leave shared state arbitrary and return any value. It cannot
rebind its caller's SSA registers. A call that returns more than once, as
`setjmp` does, is outside these semantics, so the sweep skips every function with
calls in a module that mentions `returns_twice`. No module in this build does.

The sweep submits functions with calls against this theorem and the others
against `Dispatch.verified`. Of the certified functions, 423 make no calls
and 76 of those are closed. The other 1,550 make calls and 221 are closed.
`dispatch.returning` in the summary reports the second group and each receipt
records its machine in `returning`. Functions with inline assembly are not
proposed. Checked arithmetic is an instruction rather than a call here.

To check the proposals from the emitted function to the kernel, run
`python3 tests/extractor/test_dispatch_sweep.py` after `lake build`.

#### Selectors through phis

A certificate lists, per block, the phi results it relies on. Every edge into
the block, back edges included, must give each of them a definite input, and
the entry block may list none.
[Dispatch.verifiedJoins](../solver/Solver/Flow/Dispatch.lean) and its
returning and call-result forms carry this through execution. An `unreachable`
terminator has no selector, so its block is admitted. Reaching it is outside
this property.

A replay over the emitted functions of the minimal build had the kernel accept
4,159 selector proposals with no failed batch, up from 3,569. The closed count
rose from 298 to 332. As below, this replay skipped the inventory identity
check, so the tables here keep their earlier counts.

#### Selectors over callee results

[Dispatch.verifiedDefinedCalls](../solver/Solver/Flow/Dispatch.lean)
covers selectors computed from the result of a direct or indirect call to a
function that is not an LLVM intrinsic. The returning machine accepts any
register state on return, so no contract over it can promise a word. The
theorem instead takes any machine whose steps refine the returning machine and
asks for `ContractSatisfied` on two guarantees: a return into a named result
leaves a word there, and, where needed, loads do too. `answering_answers` and
`answering_returns` show that the call premise holds on the restricted machine
and that a pending call can still return there. Every such certificate is
conditional. It does not show that any callee in this build meets the premise.

A replay over the emitted functions of the minimal build had the kernel accept
3,569 selector proposals with no failed batch. Of these, 1,580 rest on the
call premise, 813 of them also on the load premise. The closed count is 298.
The replay skipped the inventory identity check of the full sweep, so the
tables here keep their earlier counts.
### Write exclusion through direct callees

[CallGraph.ReadOnly.verified](../solver/Solver/CallGraph/ReadOnly.lean)
enters each callee body, saves the caller continuation and shows that no
step of the selected CPU writes RAM or MMIO. The whole-build search binds
a direct call to a non-weak definition in the same unit, or else to the
one strong definition among the objects in `vmlinux.a`. It keeps the
functions whose whole call tree stores nothing. Indirect calls, inline
assembly, LLVM intrinsics without a scalar evaluator and unbound symbols
exclude a function from this count.

[CallGraph.ReadOnly.verifiedTemplates](../solver/Solver/CallGraph/AsmReadOnly.lean)
also admits blank templates and the read templates of
[Isa.ReadTemplate](../solver/Solver/Isa/ReadTemplate.lean) anywhere in the
tree. It keeps a `binaryBinding` premise: while such a statement is pending,
the implementation takes a hardware interleaving step or returns from it. A
blank template executes no instruction and a read template executes one of
its encodings. On `3a2c62e9` with the same IR snapshot, 49 further functions
with direct calls are `ConditionallyMachineVerified` under that premise. None
is counted as `ClosedForProperty`. Their receipts are in
`read-only-callees-templates.jsonl`.

On `beeee83a` with the IR snapshot below, 241 functions with direct calls
are closed, 180 of them through a callee in another unit. The 1,545
functions of the write exclusion row make no such call, so the two rows
are disjoint. Symbol binding, like extraction, is an input to the theorem.
The claim does not cover other CPUs, devices or runtime text patching.

To repeat the count, extract with `klean-extract llvm --pack
tests/extractor/preempt.toml --work-dir W/ir --json W/extract.json` and run
`python3 usecases/linux/scripts/callees.py --build-dir B --work-dir W
--inventory W/extract.json --lock W/lock`.

### Step bounds through direct callees

[CallGraph.Budget.verified](../solver/Solver/CallGraph/Budget.lean)
bounds the steps of the selected CPU from function entry, including every
step of every callee, the call and the pop. The bound holds on unfinished
executions and under interference from other CPUs and devices. It does not
say that the function returns. Symbol binding follows the write exclusion
search above. The search keeps a function only if its whole call tree has
no call cycle, no CFG cycle, no indirect call, no inline assembly, no
unbound symbol and no LLVM intrinsic without a scalar evaluator. Callees
may store.

On `23835f86` with the minimal build IR, 201 functions with direct calls
are closed, 157 of them through a callee in another unit. The median bound
is 32 steps, the largest 156, and the largest tree has 7 callees. The step
bound row counts functions without returning calls, so the two rows are
disjoint. A function here can also occur in the
[returning call](#write-exclusion-and-access-order-across-returning-calls)
count, which bounds only its own steps.

To repeat the count, extract as above and run
`python3 usecases/linux/scripts/callees.py --step-bounds --build-dir B
--work-dir W --inventory W/extract.json --lock W/lock`.

### Pointer casts and checked arithmetic

The write exclusion and step bound searches also accept `ptrtoint`,
`inttoptr`, checked arithmetic and the field reads of its result. Both
properties hold for every register value, so they do not depend on the
pointer provenance that an integer round trip loses. Defined stores does
not use this admission.

A replay over 16,979 emitted functions compared the searches before and
after this change. The kernel accepted every newly proposed certificate,
for 918 functions. The replay did not repeat the inventory identity check
of the full sweep, so the table above keeps its earlier measurement.

| Proposal | Before | After |
| --- | ---: | ---: |
| Write exclusion `7c50421b` | 1,761 | 1,854 |
| Step bound `7c50421b` | 2,034 | 2,143 |
| Step bound with returning calls `7c50421b` | 6,257 | 7,040 |

The earlier column counts proposals made by the previous search on the same
input. Only the new certificates were checked in this replay.

### Step bounds for ranked loops

The whole-build SSA replay also submits call-free functions with loops to
`InductiveBound`, which the fixture replay in `solver/flow/forward.py`
already used. Only certificates Lean can check from their edge rows are
proposed; path enumeration is not. These functions have no acyclic rank,
so the row does not overlap the step bound row above.

| Proposal over 16,979 emitted functions | Accepted by the kernel |
| --- | ---: |
| Step bound for functions with ranked loops `59fbf138` | 96 |

All 96 use linear ranking. A bound can be as large as the counter's word
range and says nothing about successful return. Loops in functions that
make calls are excluded. The replay did not repeat the inventory identity
check of the full sweep, so the table above keeps its earlier measurement.
The historical Linux-only search at `59fbf138` predates nested ranks.
At `b8658368`, Linux accounted for 107 internal bodies and 287 direct
callers. See the [three-image replay](../tests/summary/README.md#replay-of-production-cyclic-functions)
at `66962af2` for the two combined series.

### Step bounds through `asm goto`

`StepBound.VerifiedBranching` adds to the returning-call machine a step from
an output-free inline-assembly `callbr` to any of its listed labels, with
arbitrary memory. Each branch and each call return counts once; callee and
assembly instructions do not. `Term.callbr` now carries every indirect label.

| Proposal over 16,979 emitted functions | Accepted by the kernel |
| --- | ---: |
| Step bound for functions with `asm goto` `08d474ee` | 58 |

The emitted functions with an output-free `asm goto` include others that have
further assembly statements or loops; this search does not submit them. The
replay did not repeat the inventory identity check of the full sweep, so the
table above keeps its earlier measurement.

### Step bounds for ranked loops in functions that make calls

The same edge rows are checked on the returning-call machine
(`LoopBound.VerifiedReturning`). A return from a call counts as one step of
the caller and may leave any value in the result register, so a counter that
depends on a call result stays unranked. Callee steps are excluded, and
neither termination of a callee nor a return from it is claimed. The table
below excludes functions with an assembly template that is not blank, which
are [counted separately](#ranked-loops-with-inline-assembly).

| Proposal over 16,979 emitted functions | Accepted by the kernel |
| --- | ---: |
| Step bound for functions with ranked loops and calls `852613bf` | 318 |

These functions make external calls, and the rows above for ranked loops and
for returning calls do not include them. The replay did not repeat the
inventory identity check of the full sweep.

### Write exclusion across read-only inline assembly

[ReadOnly.verifiedTemplates](../solver/Solver/EndToEnd/AsmReadOnly.lean)
extends the returning-call exclusion to three template shapes: a `mov` from
`%fs` or `%gs` memory, the bit-counting instructions between substituted
operands, and `pause`.
[ReadTemplate.frame](../solver/Solver/Isa/ReadTemplate.lean) proves that every
encoding of these shapes preserves x86 memory. That each template return in an
implementation executes one of those encodings is the residual
`binaryBinding` premise. These certificates therefore count as conditionally
machine verified and not as closed.

A replay over 16,979 emitted functions proposed 397 functions, and the kernel
accepted all of them. The replay did not repeat the inventory identity check
of the full sweep. The returning-call search rejects every one of these
functions, so the counts do not overlap. The sweep reports them as
`read_only.read_templates`. Templates that store, lock a read-modify-write,
access a port or hold more than one instruction remain rejected.

### Step bounds across straight-line inline assembly

[StepBound.verifiedTemplates](../solver/Solver/Flow/StepBound.lean)
bounds the own steps of a function on the returning-call machine, counting
each assembly statement once, when every template passes
[StraightTemplate.straight](../solver/Solver/Isa/StraightTemplate.lean).
That check admits only listed mnemonics, optionally after `lock`, and so
rejects jumps, calls, returns, `rep`, labels and assembler directives. It also
rejects a trailing `lock`, quotes, block comments and unread escapes. At
`d5bea3ef` (#1810) it also rejects LLVM dialect alternatives
(`$(`, `$|`, `$)`), whose discarded arm could hide a trap mnemonic from
the comment-stripping tokenizer. The
result is a text check paired with a bound on the abstract SSA machine. No
theorem relates it to the linked image: that each statement executes just those
instructions is the residual `binaryBinding` premise, so none of these
certificates is closed. Callee steps are excluded.

A replay over 16,979 emitted functions proposed 1,788 functions with
assembly, and the kernel accepted all of them. The sweep reports them as
`step_bounds.straight_templates`. The replay did not repeat the inventory
identity check of the full sweep.

### Write exclusion and access order across returning calls

[ReadOnly.verifiedReturning](../solver/Solver/Flow/ReadOnly.lean) and
[AccessOrder.verifiedReturning](../solver/Solver/Flow/AccessOrder.lean)
cover functions that make calls, on the same returning-call machine. Both
claims concern the steps of this invocation only: a callee may read and
write anything. Inline assembly and `llvm.*` intrinsics without a scalar
evaluator are effects of the caller, so these two searches do not propose
functions containing them, apart from the blank templates below. The sweep
reports these rows as `returning_calls`, apart from the call-free rows, and
skips modules that mention `returns_twice`.

A blank assembly template is the exception: it executes no instruction, so
the search proposes functions whose only assembly is such a barrier. Over the
emitted functions of the minimal build this adds 28 write exclusion and 61
access order certificates, all accepted by the kernel. This replay also skipped
the inventory identity check.

A replay over the emitted functions of the minimal build had the kernel
accept 4,315 write exclusion and 484 access order certificates. No batch
failed. The replay skipped the inventory identity check of the full sweep,
so these counts are not part of the tables above.

### Step bounds across inline assembly

[StepBound.verifiedReturning](../solver/Solver/Flow/StepBound.lean)
applies to any call without a scalar evaluator, so the step bound search also
submits functions that contain inline assembly. A statement counts once. The
bound claims nothing about the instructions inside it, including whether they
finish, and `callbr` stays excluded. No other claim of this search changes.

A replay over the 16,979 emitted functions of the minimal build had the kernel
accept **2,742** additional step bounds with no residual premise, and reject
none. In 197 of them every assembly statement is a blank barrier. The replay
skipped the inventory identity check of the full sweep, so these are not part
of the tables above. The sweep reports them within the returning-call row and
again as `step_bounds.returning_calls.inline_assembly`.

### Ranked loops with inline assembly

The two rules above compose. A ranked loop may contain assembly statements,
each counting once on the returning-call machine, with or without other calls.
A counter that depends on a statement's output stays unranked, and `callbr`
stays excluded.

A replay over the emitted functions of the minimal build had the kernel accept
**98** further step bounds in functions with a non-blank template, and reject
none. These functions appear in neither table above. The replay skipped the
inventory identity check. The sweep reports them within the returning-loop row
and again as `step_bounds.returning_loops.nonblank_assembly`. The wider
`inline_assembly` subset of that row also counts functions whose statements are
all blank barriers, 5 more in the same replay.

The returning-call search also reads either field of a two-word call result,
whose value the machine leaves arbitrary. A field read of any other aggregate,
including one that reaches it through a phi or select, is replayed as an
unsupported member, whose value is likewise arbitrary.
Replayed over the emitted functions of the minimal build, this adds **63** step
bound, **10** write exclusion and **11** access order certificates, all
accepted by the kernel. These too are outside the tables above.

### Functions that access their own stack slots

[PrivateSlot](../solver/Solver/EndToEnd/PrivateSlot.lean) runs integer
accesses and lifetime markers on a non-escaping `alloca` slot on the frame's
own memory. Its machines differ from `Hardware.machine`, so the sweep reports
these rows apart, as `private_slots` and `private_slots_returning`, and only
for functions that no ordinary search proposes for the same property.

A replay over 16,979 emitted functions had the kernel accept every proposal.
It did not repeat the inventory identity check of the full sweep.

| Property | Without external calls | Across returning calls |
| --- | ---: | ---: |
| Write exclusion outside the slots `c01483ef` | 3 | 3 |
| Access order outside the slots `c01483ef` | 9 | 4 |

The yield is small because few slots stay private: of 4,834 slots, 305 are
used only as the address of an integer access or lifetime marker, and most of
the others are passed to a call. The certificates do not show that a lowered
binary keeps a slot apart from shared memory.

### Write, progress and order contracts for emitted SSA

For these four properties the sweep checks every source unit, symbol
and canonical function hash against the extraction inventory.
It emits one SSA definition per candidate and audits a separate theorem for each applicable property. Functions with
unsupported instruction placeholders are excluded. Each receipt records
the definition digest, proof inputs and residual categories.

The [control projection](../solver/Solver/Flow/SSA.lean) distinguishes
a step of the selected LLVM CPU from interference, even when the event
labels coincide. `View.frameLift_sound` lifts each control invariant to
reachable states. Other CPUs and devices may run between steps.
`Verified.discharge` consumes only the matching `ContractSatisfied` proof
at the same entry, preserving the caller's remaining obligations.

- **Write exclusion** covers 1,545 functions in 348 units. Every selected
  step preserves physical memory and its metadata. MMIO reads can still
  change device state.
- **Step bounds** cover 1,847 functions in 377 units in the sweep
  recorded here. Lean checks a budget
  for each block against the emitted body length and every successor.
  The largest entry budget is 98. Erasing the counter preserves executions.
  The bound counts only steps by this invocation. It gives no scheduling,
  return or fault-freedom guarantee.
- **Defined stores** cover 414 stores in 167 functions in the sweep
  recorded here. A backwards
  register analysis proposes the invariant checked at every assignment.
  The CPU cannot request a shared poison store or add poison marks to RAM.
  For 99 functions, `AllAssumptionsHold` still requires the exact
  `softwareContract` for defined results of relevant loads. The other
  68 need no load premise in that sweep. Order or progress proofs cannot supply it.
  The consolidated count at the top of this file is **254** certified /
  **112** closed, from the later replay in
  [Selector load dependencies and guarded store payloads](#selector-load-dependencies-and-guarded-store-payloads).
- **Access order** covers 101 functions containing both loads and stores.
  Lean checks a set of block entries reachable after a store, including
  back edges. After a RAM or MMIO write, no later step by this invocation
  issues a RAM or MMIO read. Visibility and device drain remain open.

Closure here ends at the emitted SSA definition. The sweep does not
establish faithful lowering from the source or binding to linked bytes.

### Selector load dependencies and guarded store payloads

A separate Linux 7.4 minimal build replay used Clang 19.1.7 and checked
the same 16,979 function identities from 773 C units before and after
the change. The baseline search at `07f02929` already includes scalar
intrinsics and later extraction changes. The historical tables above
retain their original measurements.

| Register search | Certified before | Closed before | Certified after | Closed after |
| --- | ---: | ---: | ---: | ---: |
| Branch and switch selectors `7661c060` | 1,989 | 298 | 2,813 | 400 |
| Shared store payloads `7661c060` | 221 | 89 | 254 | 112 |
| Caller store payloads with external returns `7661c060` | — | — | 482 | 482 |

Every previous certificate was retained. The 102 additional closed selectors
are newly admitted functions, including 70 with assembly. The emitted SSA
treats assembly as a call that may return any value and change memory.
No fact is inferred about its result. This says nothing about execution
of the assembly itself.

`Dispatch.verifiedSlice` and `verifiedReturningSlice` check the
`required_loads` list in each conditional receipt. Removing a needed
binding fails replay. Across the 1,691 baseline conditional functions,
the load contract now covers 3,687 of 6,685 named loads. In the older
1,676-function cohort it covers 3,628 of 6,613 loads, reducing obligations
in 1,117 functions. Each still needs at least one load. The largest group
has 917 functions whose required loads all use GEP results as addresses.

Eight previously conditional store certificates closed and 15 newly
admitted ones closed. A load followed immediately by a comparison and a
branch on that comparison cannot carry poison into a successor. Poison
would fault at the branch. This proves a store property only. It does
not prove the branch selector itself defined. The separate returning-call
row allows arbitrary return values and memory changes and excludes callee
writes. Its coverage may overlap the reduced product below.

[LoadFrame](../solver/Solver/EndToEnd/PrivateSlot.lean) connects both load
contracts to private and translated RAM bytes at the read. A defined
store covers a private subrange. A non-escaping slot supports exact
forwarding on the private-slot machine. On the ordinary hardware machine,
private placement needs evidence from the embedding. Initialized globals
and earlier RAM writes require preservation of the relevant physical
poison marks across interference. The sweep leaves these obligations
open wherever it lacks that evidence.

### Defined store payloads across returning calls

The [reduced product](../solver/Solver/Llvm/ReducedProduct.lean) checks
store operands at every reachable instruction using predecessor-specific
register bounds, including phi snapshots and widened loop invariants.
`Reduced.verifiedStores` proves `DefinedStores.contract` on
`Dispatch.returning` for entry with the declared number of word arguments.
The caller cannot request a poison shared store or set a new RAM poison
mark in its own CPU steps. Calls can change memory and return poison.
Callee writes, selector safety, termination and linked execution are
outside this property.

The search treats inline assembly and intrinsics without a result
rule as calls. A reply can change the result register. Values saved
in other SSA registers survive. A store of the reply itself requires
evidence of definedness. The property excludes writes inside assembly
and intrinsics, including memory copies and fills. The sweep still
rejects intrinsic range attributes, unsupported lowering and units
with `returns_twice`.

A store-only replay compared both searches on 773 freshly extracted
units of the minimal build. The search at `ae5b2b78` closed 574 of
the 8,113 functions containing a store. All 574 proofs replayed with
the same cuts. Of the 921 additions, the old search excluded 228 for
inline assembly, 490 for intrinsics and 203 for both. Of the 431
functions with assembly, 393 had a nonblank template. These counts
give no credit for the instructions inside those templates.

| Emitted SSA functions | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Minimal build, caller store payloads `cce6ba0a` | 16,979 | 1,495 | 1,495 | 1,495 |

The earlier replay at `a298668a` included 96 cyclic functions and 454
with external calls among its 574 proofs. It covered all 89 functions
closed by the register search under a different entry contract.
Keep the two counts separate.

The Linux and musl sweeps record `defined_stores.reduced_product` and
`reduced-stores.jsonl`. The standalone `klean-solve flow --reduced-product`
command used by the BusyBox sweep reports `defined_stores` alongside the
selector tiers. Store and selector certificates are audited independently.

### What the conditional Flow count means

The function sweep at `1327b9f` used two proofs of the same
`Flow.balance` contract. The counts
are disjoint. Every function in both groups still requires a binding to
the actual execution.

#### 645 functions with local invariants

The sweep reconstructs each candidate from the frozen LLVM files, matches
its source, symbol, IR hash, status and interface hash to the call graph,
and replays the scanned invariant in Lean. It audits the resulting machine
theorem for each function, including those with warm cache hits. The graph
SHA-256 is `10b37717d275f5bd8143359b88615548018857a41ce2ec4fd2ebc0515c97340c`.

At every reachable block entry, the ordered effects respect resource
exclusions and release only held resources. A return restores the
declared exit state.
The proof uses `View.frameLift_sound` and retains two premises in
`AllAssumptionsHold`.

- `binaryBinding` fixes the observed entry and requires each change of
  observation to follow a graph edge or a return. Other steps may stutter.
- `softwareContract` requires `ContractSatisfied` for the actual block
  effects, including calls, on the same machine and initial state.
  The effect interpreter can fail. The proof rules out that failure.

A caller can consume the exact balance contract through
`Verified.discharge`, retaining both premises and its own dependencies.
These counts cover balance and exclusions in the selected projection.
Linked execution and callee implementations remain unproved. For other
packs, additional `req:` guards stay local to the scanned certificate.

#### 2,757 functions with transitive resource preservation

The sweep compares the call inventory with the extractor and resolves
direct targets by source unit and visibility. It removes bodies with
inline assembly, declared effects, explicit interfaces, unsupported
transfers or unresolved, ambiguous or indirect calls. It propagates
each removal back to callers until no edge leaves the remaining set.
This includes 2,431 leaves and 326 callers with 413 distinct directed
edges. Of those edges, 280 cross translation units. Six functions call
themselves directly.

Lean checks the indexed graph and the projected actions of each reconstructed CFG.
Each projected action must be a return and every call must resolve
inside the set. The transition relation permits arbitrary call order,
recursion and return. A missing body or open effect permits arbitrary
resource changes. The invariant keeps every stack entry inside the
checked set and preserves the incoming holdings, including duplicates.
`View.frameLift_sound` lifts this invariant to reachable machine states.
`CallFrame.effects` supplies `ContractSatisfied` for the exact block
effects required by `Flow.balance`.

Two `binaryBinding` premises remain in `AllAssumptionsHold`. The block
observation must match entry and control transfers. The invocation
stack and resource observation must match entry and every machine step,
including interference, by stuttering or following a projected move.
Neither call resolution nor the local instruction receipts prove these
bindings for the Flow row. The [linked counter proof](#linked-preemption-counter-preservation)
discharges a separate preserving case directly from executable bytes.

### Subsystem totals

The [scope manifest](../usecases/linux/packs/sweep.toml) partitions C
inputs by source path. The first four columns retain the historical
`1327b9f4` function sweep. Frame proofs are a subset of Flow. The six
site columns follow the [inline inventory](../usecases/linux/SUBSYSTEM_REPORT.md#subsystem-inventory)
at `c32d1e23`. Each row satisfies local + debt = sites. Nonempty effects
are included in closed sites.

| Scope | C units | Functions | Flow | Frame proofs | Sites | Local | Conditional | Closed | Debt | Nonempty |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| mm `c32d1e23` | 58 | 1,680 | 246 | 185 | 2,947 | 2,938 | 2,590 | 2,293 | 9 | 1,717 |
| fs `c32d1e23` | 95 | 2,224 | 385 | 217 | 3,255 | 3,255 | 3,037 | 2,846 | 0 | 1,821 |
| ipc `c32d1e23` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| kernel/locking `c32d1e23` | 9 | 138 | 29 | 10 | 561 | 560 | 542 | 518 | 1 | 379 |
| kernel/sched `c32d1e23` | 4 | 672 | 187 | 114 | 1,285 | 1,285 | 1,143 | 1,014 | 0 | 759 |
| drivers `c32d1e23` | 88 | 2,386 | 286 | 280 | 1,171 | 1,171 | 787 | 640 | 0 | 547 |
| net `c32d1e23` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| crypto `c32d1e23` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| kernel/bpf `c32d1e23` | 60 | 2,544 | 676 | 570 | 2,901 | 2,891 | 2,577 | 2,251 | 10 | 1,502 |
| Other `c32d1e23` | 459 | 7,335 | 1,593 | 1,381 | 9,949 | 9,751 | 7,046 | 5,612 | 198 | 4,136 |
| Total `c32d1e23` | 773 | 16,979 | 3,402 | 2,757 | 22,069 | 21,851 | 17,722 | 15,174 | 218 | 10,861 |

The following historical SSA breakdown at `64468253` predates the later
step-bound and store-payload counts. Local and conditional counts coincide.
Only defined stores have a smaller closed count.

| Scope | Write exclusion | Step bound | Stores conditional | Stores closed | Access order |
| --- | ---: | ---: | ---: | ---: | ---: |
| mm `64468253` | 90 | 113 | 8 | 2 | 6 |
| fs `64468253` | 132 | 170 | 33 | 11 | 17 |
| ipc `64468253` | 0 | 0 | 0 | 0 | 0 |
| kernel/locking `64468253` | 6 | 9 | 2 | 2 | 0 |
| kernel/sched `64468253` | 54 | 72 | 9 | 4 | 7 |
| drivers `64468253` | 153 | 194 | 19 | 11 | 17 |
| net `64468253` | 0 | 0 | 0 | 0 | 0 |
| crypto `64468253` | 0 | 0 | 0 | 0 | 0 |
| kernel/bpf `64468253` | 292 | 314 | 24 | 11 | 19 |
| Other `64468253` | 818 | 975 | 72 | 27 | 35 |
| Total (earlier sweep) `64468253` | 1,545 | 1,847 | 167 | 68 | 101 |

## Minimal build and assembly accounting

| Minimal build input at `836a8563` | Value |
| --- | --- |
| Linux | 7.4.0+ at `f69035c81d74357401522b7e4275fa6d7f482a85` |
| Build | x86-64 `build-minimal`, LLVM=1, SMP, BPF JIT |
| Config SHA-256 | `55270e65c591b8f013435708716d5629223a4e97619eab11c448e72c4df92edc` |
| Compilation database SHA-256 | `09c08aad8a502ce306bf7229c331150f0e24714f6a566b4a3b84145a7683ae3d` |
| Records | 818 total, 773 C units and 45 standalone assembly inputs |
| LLVM | 826,857 operations, zero unknown operations |
| Ordered site SHA-256 | `1002fef04e1e2e36631e78f454aee0a9d973198ab475baa0a3d1109d9278c00e` |

The sweep hashes all 773 LLVM files before and after replay. The SHA-256
of the compact, sorted JSON map from file names to SHA-256 digests is
`ea104f36a17a7cce908da414c2249d050ec702924fcf0ed8a0874788894550f9`.
The names include the source paths, so relocating the inputs changes this digest.

**22,069 inline assembly sites** is the denominator throughout. Counting
only through each function's first multiline `callbr` reproduces the older
20,436. The other 1,633 sites occur later in those same functions.
Standalone assembly files are outside this count.

In the historical `029c18f2` sweep, the cutoff omitted 1,330 instruction receipts, 233 empty compiler
barriers and 70 unresolved sites. The latter comprise 18 control-flow,
44 ISA contract, 3 privilege and 5 interrupt obligations. Every omitted
site still needs binary binding. The sweep checks the two disjoint parts
against the full stream at each tier and reconciles each part across
subsystems. Read `callbr_partition` under `assembly` or an individual
scope for both sets of tiers and the later sites' primary debt.

The [current inventory](#linked-inline-assembly) at `c32d1e23` includes
both parts. The following subsections retain the earlier experiments
and their original proof boundaries.

### Historical locked-site and assembly sweeps

**Atomic ops = 0** counts the LLVM opcodes `atomicrmw`, `cmpxchg` and `fence`.
The sweep cross-checks these counts against Clang IR. It separately
finds zero `load atomic` and zero `store atomic` instructions in this build.
The LLVM counter excludes inline instructions.
Of 3,455 locked x86 templates, 3,453 have sequential instruction
proofs and two `cmpxchg16b` sites use the system interface. The same 3,453
also have atomicity receipts in the x86-TSO word semantics. Ordering between
cells and closed atomicity remain open.

The sweep groups the locked templates by extracted instruction kind.
The same sites have different proof obligations in the two rows below.
The sequential receipts cover 2,337 read-modify-write, 584 compare-exchange
and 534 exchange-and-add sites. None of them alone establishes atomicity under
interference. These counts are subsets of the 22,069 sites and do not increase that total.

| Property on locked inline sites | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Canonical sequential effects `64468253` | 3,455 | 3,455 | 3,453 | 0 |
| Concurrent atomicity `0330fe77` | 3,455 | 3,453 | 3,453 | 0 |

`Solver.Isa.LockedAtomic.receipt` covers 2,337 read-modify-write, 582
compare-exchange and 534 exchange-and-add sites through 30 instruction
receipts. For every interleaving of other processors between LOCK and unlock,
the value read is the one in shared memory when the lock was taken, and shared
memory changes only by the store the decoded instruction computes from it.
Peers may keep buffering stores while the lock is held. The status is
conditional on two assumptions: processors implement LOCK as the
[x86-TSO](https://www.cl.cam.ac.uk/~pes20/weakmemory/x86tso-paper.tphols.pdf)
semantics require, and accesses to one cell all use its address and width.
Overlapping widths, page translation and device memory are outside
these assumptions. No source-level lock or ordering property follows.

At `029c18f2`, of 12,308 sites with a memory clobber, 4,427 are empty compiler barriers,
7,743 have other local certificates and 138 remain unresolved. Of the
locked templates, 3,247 also carry a memory clobber. These populations
overlap. A clobber constrains the compiler and alone cannot establish
device visibility.

| Assembly result | Through first `callbr` | Full stream |
| --- | ---: | ---: |
| Empty memory clobber `029c18f2` | 4,194 | 4,427 |
| Empty register constraint `029c18f2` | 70 | 75 |
| Sequential x86lean `029c18f2` | 13,789 | 14,725 |
| System interface `029c18f2` | 2,114 | 2,503 |
| LNSym `029c18f2` | 0 | 0 |
| PrivAsmTCB `029c18f2` | 269 | 339 |
| Total `029c18f2` | 20,436 | 22,069 |

The historical sweep at `029c18f2` counted 21,730 locally certified
sites before the divider refinement. Of these, 17,303 reference 236
distinct instruction certificates. Another
4,427 match one audited empty barrier template. Of 5,457 functions with
sites, 5,258 have no residual site in the assembly command's classification.

The sweep independently rechecks site keys, lowering, canonical bytes
and machine proofs. Of 15,818 conditional results, 11,391 direct sites
use 90 distinct effects lifted by
[`Instruction.replay`](../solver/Solver/Isa/Instruction.lean) to
contracts on the issuing CPU. The `binaryBinding` premise requires dispatch, bytes,
operand allocation and the sequential step rule. Multi-instruction paths
and system interfaces receive no credit from a constituent alone.

For the other 4,427 sites, Lean checks `Site.isBarrier` and the identity
effect of zero instructions in both interpreters. The theorem
[`Occurrence.barrierReplay`](../solver/Solver/Isa/Dispatch.lean)
preserves the compiler marker on the full trace. Binding must establish
a zero-instruction interval at the selected key and its compiler marker.
The entire state stays unchanged, including the interrupt shadow. No
hardware ordering follows. Empty templates with input dependencies
are excluded from this rule.

The sweep reads the solver's debt assignment for each residual site.
The first five rows partition all 339 residuals. The last row counts
sites without a linked receipt, including all five residual categories.

| Debt | Sites | Next obligation |
| --- | ---: | --- |
| ControlFlowLiftingDebt `029c18f2` | 108 | Branching assembly and alternatives |
| IsaContractDebt `029c18f2` | 202 | Operand constraints, decoding and remaining instruction effects |
| MissingInterruptSemantics `029c18f2` | 8 | Interrupt acceptance and restore |
| MissingPrivilegeSemantics `029c18f2` | 10 | Privileged register effects |
| MissingDeviceSemantics `029c18f2` | 11 | Remaining device interactions |
| MissingBinaryBinding `029c18f2` | 21,641 | Link final instruction bytes, operands and relocations |

### Linked inline segment loads

The original [LinkedInline replay](../solver/Solver/EndToEnd/LinkedInline.lean)
at `029c18f2` closed 428 GS loads with an eight-byte symbolic operand.
The [driver](../usecases/linux/scripts/linked_sites.py) then required one
extracted definition, one nonempty template in that function and one
matching load in its linked range. Empty barriers received no credit in
this load-only search. Of 434 unique proposals,
six lacked executable file backing.

Lean checks the extracted key and constraints, both named ELF symbols,
the instruction extent and the bytes in the same file. For any prior memory,
loading that image gives the checked fetch. `Binary.decode` must recover
the segment, resolved displacement, destination register and length. At
that RIP a live issuer takes a byte-machine step satisfying `x86Rule` for
the load, including RIP advance and shadow retirement. Each receipt passes
the axiom audit before counting. The join uses the extraction and symbol
inventory as provenance. It does not establish compiler correctness,
reachability, runtime text patching, address translation or fault behavior.

### Faultable accesses that resume in line

Some sites pair one instruction with an exception table entry that resumes
at the next instruction. At `dfe626f8` the sweep discharged 18 earlier
residuals including 11 quadword loads, five `lock cmpxchg`, one `xchg` and one
`lock xadd`. The loads use
[FaultMove](../solver/Solver/Isa/FaultMove.lean). The other seven use
[FaultUpdate](../solver/Solver/Isa/FaultUpdate.lean), which requires store
permission for every byte before any effect and proves that a denied access
leaves the store, RAX and RCX unchanged at the faulting instruction.

On the ordered site stream above, the same driver before and after this
change gives these totals. No earlier discharge is lost. The earlier column
includes the [divider-clearing alternative](#divider-clearing-alternative).

| Assembly sites | Before | After |
| --- | ---: | ---: |
| LocallyCertified `dfe626f8` | 21,735 | 21,753 |
| ConditionallyMachineVerified `dfe626f8` | 15,818 | 15,818 |
| PrivAsmTCB `dfe626f8` | 334 | 316 |
| IsaContractDebt `dfe626f8` | 202 | 184 |
| Functions with every site discharged `dfe626f8` | 5,263 | 5,274 |

This historical comparison at `dfe626f8` concerns local discharge only.
The additional 18 received no machine or closed result in that replay.
See [linked inline assembly](#linked-inline-assembly) for the later
`512e2b74` and `aee449b2` checkpoints.

### Register instructions

At `f35208e4`, [PlatformRegister.effect](../solver/Solver/Isa/PlatformRegister.lean)
covers 20 sites: SERIALIZE (5), XGETBV (2), RDRAND (3), RDSEED (2),
RDFSBASE (3), RDGSBASE (1), WRFSBASE (2), WRGSBASE (1) and STR (1).
SERIALIZE retires only with an empty issuer store buffer. The CR4 gates,
the canonical address check for base writes and the zeroed arithmetic
flags of the random instructions are specified. Values of XGETBV,
RDRAND, RDSEED and STR come from an external response source. Feature
support, fault delivery, operand allocation and binary binding remain
open, so no site gains a conditional or closed result. WBINVD and VERW
stay residual because cache and CPU buffer effects remain unspecified.

At `6485d981` the same family reads the ES, DS, FS and GS selectors into a 32-bit
register, which zero-extends to 64 bits. The selector is an external
response. These 16 sites are included in the system interface total.
They gain no conditional or closed result.

### String moves

At `cb7dde55` the assembly command accepts the single-element `movsb`, `movsw`,
`movsl` and `movsq` interface with RDI and RSI tied to early-clobber
outputs. The counts include four `movsb` and `movsw` sites in
`memcpy_fromio` and `memcpy_toio`. The certificate covers either
direction flag on the virtual byte view. Device behaviour, fault delivery
and binary binding remain premises.

### Divider-clearing alternative

At `eb5e2b38` the assembly command accepts an alternative whose original path is empty and
whose replacement is an input-only `div $2` on the literal 32-bit values 0, 0
and 1. Both paths are recorded, and the replacement uses the checked register
divide certificate. The literal inputs leave EAX and EDX unchanged, which the
constraint list assumes. On a separate run, five sites move from
`ControlFlowLiftingDebt` to `x86lean`, taking the full-stream `PrivAsmTCB` from
339 to 334. Path selection, patching, operand allocation and binary binding
remain premises. The sweep tables above were not re-measured for this change.

## Reproduce

Set SOURCE and BUILD to the existing Linux source and build directories.
For the current inline assembly row, follow the [replay instructions](../usecases/linux/SUBSYSTEM_REPORT.md#replay)
at `c32d1e23`. The commands and receipt digests below describe historical
sweeps. The inline digest belongs to the 428-load replay at `029c18f2`.

```sh
export LAKE_JOBS=2
lake build Solver klean-extract klean-solve
OUT=$(mktemp -d)
.lake/build/bin/klean-extract llvm --build-dir "$BUILD" --work-dir "$OUT/ir" \
  --pack tests/extractor/preempt.toml --jobs 2 --asm-jsonl "$OUT/sites.jsonl" --json "$OUT/extract.json"
.lake/build/bin/klean-solve asm "$OUT/sites.jsonl" --json "$OUT/asm.json" --mapping "$OUT/asm-index.jsonl"
python3 usecases/linux/scripts/linked_sites.py "$BUILD/vmlinux" "$OUT"
```

`asm.json` records the canonical baseline. Read `inline-summary.json` for
the linked tiers and per-scope counts. `inline-linked.jsonl` binds site
hashes to addresses, symbols, bytes and audited theorems. Its SHA-256 is
`9df7cf2504d5b11d1b326505f1c43fd4489a32b9ceb5efb39a0fe3d27da34187`.
The full sweep includes these receipts under `assembly.linked` when
`vmlinux` is present. For that sweep use an external scratch directory
and a shared build lock.

```sh
export LAKE_JOBS=2
WORK=$(mktemp -d)
flock "$LOCK" lake build Solver EnvSpec Extractor Klean klean-extract klean-solve
lake env lean .klean/AxiomCheck.lean
python3 usecases/linux/scripts/sweep.py --source-dir "$SOURCE" --build-dir "$BUILD" \
  --work-dir "$WORK/sweep" --lock "$LOCK"
```

When `$BUILD/vmlinux` exists the sweep includes `linked` and `linked_shadow`.
To replay the linked checks after building, use a fresh directory.

```sh
flock "$LOCK" .lake/build/bin/klean-solve linked "$BUILD/vmlinux" --work-dir "$WORK/binary"
.lake/build/bin/klean-solve linked "$BUILD/vmlinux" --saves --work-dir "$WORK/allocated"
.lake/build/bin/klean-solve linked --ports "$BUILD/vmlinux" --work-dir "$WORK/ports"
flock "$LOCK" .lake/build/bin/klean-solve linked --shadow "$BUILD/vmlinux" --work-dir "$WORK/shadow"
```

`shadow.jsonl` records each checked address, operation and byte sequence.
Its SHA-256 is
`e61d1001e9ef960cc263cb6745f9823d4e9b0ee427fd256f1419abd780bc412f`.
The shadow summary also records the digests of the input image,
`spans.txt` and `ShadowReplay.lean`.

`linked.jsonl` records addresses, symbol aliases, widths, bytes, replay
paths and theorem names. Its SHA-256 is
`71c8289079aa43df1c36151198a7336e03d45f7b03bf0090486c08dcf8883401`.
`summary.json` also records the digest of `LinkedReplay.lean`.
The sweep reports range-exit bounds under `linked.range_bound`. The standalone
command emits `RangeBounds.lean` and `range-bounds.jsonl` with offsets,
symbol slots, widths, bytes, per-instruction ranks and entry bounds. The
receipt SHA-256 is
`c777056ce43f9bc59c86a31de7597f86c129d62ab8917fa5219bf17d275e8d66`.

The sweep exposes scalar store footprints under `linked.writes`. The
standalone report uses `writes`. The ordered store widths in `writes.jsonl`
are checked in `Writes.lean`. The receipt SHA-256 is
`7632023b9619cf9e1fc42324fe8cb6f04afa77cc0b0f33f494653788c606ab4c`.

The port results are in `ports.tiers` and `ports.rejected` under `linked`
in the sweep. The standalone command writes these fields at the report
root alongside the range results. It emits `PortReplay.lean` and
`ports.jsonl` with receipt SHA-256
`447830e43b5bd478c3bdb9f8d971de022df6357fb76059d5a71309a5e151b19f`.
The full and port-only commands both report `ports.serial` in `summary.json`.
Its batches identify the input and output addresses, branch sites, masks
and theorem names. `SerialReplay.lean` imports the same checked `ElfData`
as translated replay. Its SHA-256 is
`bd8f8bbec4fc221815563b970c3a5d76ecccac2f32e7c7b138699d8b637522be`.
`pointers.jsonl` records each accepted slot, target and batch theorem (SHA-256 `a10cf57ac5d63a2c6069dc1fb3fc083bfe4cca94e86fa9383fc13855fb841f2b`), and `summary.json` records the digests of `LinkedReplay.lean`, `PortsReplay.lean` and `Pointers.lean`. The full sweep exposes these counts under `linked.pointers`.

The [slot bound replay](https://github.com/eunomia-bpf/leancc/pull/396)
used the same range receipts and added a theorem and row index for each
bounded slot. Its `pointers.jsonl` has SHA-256
`9d7f9ec239f56bec923cb4c920a9961fec4733c8efad29c7a6b93f7fc0aa3565`.
The `pointers.step_bound` report counts 990 straight-line slots and 83
forward-branch slots. The 20 cyclic or backward-edge slots retain only
their stability result.

The Linux sweep reports `linked.interleaved`. The standalone report uses
`interleaved`. Each row in `interleaved.jsonl` identifies the symbol slot,
file offset, partition and audited theorem. Its SHA-256 is
`32119a1b850b83b5cd543aadbd54843411f2dbf67a2fb3b5697062764504dc3a`.

The translated result is under `linked.translated` in the Linux sweep and
`translated` in the standalone report. `translated.jsonl` adds physical
addresses, file offsets and checked symbol slots. The `prefixes` field
under `translated` reports the four tiers and the largest straight-line
bound. Each `prefix_steps` is the number of spans in the same checked
partition used by the named translated theorem. To repeat only the Lean
checks with the original executable and generated files, run

```sh
DIR="$WORK/binary"
LEANCC_ELF="$BUILD/vmlinux" lake env lean -DwarningAsError=true --root="$DIR" \
  -o "$DIR/ElfData.olean" "$DIR/ElfData.lean"
LEAN_PATH="$DIR" lake env lean -DwarningAsError=true "$DIR/TranslatedReplay.lean"
LEAN_PATH="$DIR" lake env lean -DwarningAsError=true "$DIR/InterleavedReplay.lean"
```

The default Flow property uses `tests/extractor/preempt.toml`. Pass
`--pack usecases/linux/packs/resources.toml` for a separate resource
sweep in a fresh directory. The subsystem boundaries stay the same.

The sweep checks function identities, cold and warm graph hashes, proof
counts, ordered site hashes and per-instruction receipts before writing
`summary.json`. Read `tiers` for Flow, `dispatch.tiers` for selector
definedness and `assembly.tiers` for instruction effects. The `ir` field
records the module digest and atomic load and store counts.
`flow_machine` and `call_frames` give the separate proof counts and residual
categories. The latter records digests of the replay and `frames.jsonl`,
which maps graph indices to source units, symbols, IR hashes and callees.
The cold and warm cache counts cover only the local invariant path.
`dispatch.jsonl` records function identities, definition digests, block
entry facts, residual categories and branch and switch counts. Its SHA-256
is `960453e5131760ea2bf7dd7aa46bb86dbb84fd8cc4e550c02b23946fdf23aea4`.
The `read_only`, `step_bounds`, `defined_stores` and `access_order` entries
give SSA tiers and receipt digests. Their JSONL file names use hyphens in
place of underscores. Each `scopes` entry reports all seven sets of tiers.
`assembly.machine` records the direct and barrier references and proof shard digests. The
`atomic_opcodes` breakdown must sum to `atomic_ops`. The assembly report
retains the category counts through and after the first `callbr`.
The per-scope `primary_debt` partition excludes `MissingBinaryBinding`,
which counts the sites still missing a linked receipt. `locked_by_category` and
`memory_clobbers_by_category` are overlapping counts. The latter includes
nonempty assembly with a memory clobber. The sweep checks the compiler
barrier flag against the extracted constraints at each site.

The `assembly.locked_tiers` totals and `locked_kinds` entries separate
sequential effects from concurrent atomicity. The sweep reconciles the
scoped kinds with the extractor and the solver's site categories.
