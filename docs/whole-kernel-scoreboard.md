# Whole-kernel scoreboard

## Property-relative coverage

Measured 2027-01-01 UTC with Clang 19.1.7 and Lean 4.35.0 on the
minimal bootable build. The extractor, Flow and assembly rules are from
`e038f64`. Function counts for different properties can overlap. Each row
uses its own denominator. Zero means no proof at that tier was produced.

| Property and unit | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Minimal build, [preemption balance](../tests/extractor/preempt.toml), functions | 16,979 | 645 | 645 | 0 |
| Minimal build, no poison shared stores on emitted SSA, functions | 16,979 | 216 | 216 | 81 |
| Minimal build, canonical sequential instruction effects, inline assembly sites | 22,069 | 17,195 | 0 | 0 |

- **Extracted** counts parsed LLVM functions or inline assembly sites
  from the compilation database.
- **LocallyCertified** requires successful reflective replay and axiom audit.
  The [Flow proof](../solver/Solver/EndToEnd/Flow.lean) checks a binary
  discipline for preemption increments and decrements. Of 860 active functions, 645 passed, 102 released an unheld
  resource, 40 had conflicting states, 33 had conflicting exits and 40
  hit a forbidden held state in this projection. The other 16,119 functions
  are inactive. Neither participation nor a resolved call edge counts as a proof.
- **ConditionallyMachineVerified** requires a theorem on reachable states
  of one machine, with residual assumptions in its premises.
- **ClosedForProperty** requires transitive implementation, hardware and
  artifact obligations to be settled for the named property.

### Defined shared stores on emitted SSA

The [store checker](../solver/Solver/EndToEnd/DefinedStores.lean) covers
**216 functions in 129 C units**, spanning 866 blocks and 540 stores.
126 functions have multiple blocks. Every counted definition contains a
store. The property holds for all reachable controls from function entry,
including repeated loop iterations. It does not require a store to execute.

The sweep reconstructs every source-qualified function and compares its
canonical hash with the extractor. It traces store operands backwards to
infer a set of registers. Lean checks all assignments to those registers
and all stores in every block of the emitted definition. The rules cover
concrete arguments and constants, freeze, integer extensions, unflagged
truncation, comparisons, select, bitwise operations and wrapping addition,
subtraction and multiplication. Calls, unsupported instructions and
unproved payload dependencies stay outside the receipts. The sweep also
excludes stores that the emitter lowers to an undefined operand.

`DefinedStores.verified` uses `View.frameLift_sound` on the LLVM hardware
machine. From an `Effect.enter` state with arbitrary word arguments,
the selected CPU cannot request `storePoison`, even before routing to RAM
or a device. Its LLVM steps cannot set new physical RAM poison marks.
Other CPUs and raw hardware may still write. The proof does not establish
address validity, fault freedom, termination or global memory initialization.

- **81 closed functions** contain 215 stores. Their residual ledger is
  empty. Untracked loads may still return poison.
- **135 more functions** require `ContractSatisfied` for
  `DefinedStores.reads` on the same machine and initial state. A private
  or shared load that resumes into a tracked register must leave its
  result free of poison. The obligation appears in `AllAssumptionsHold`.
  `Verified.discharge` consumes the exact store contract given entry and
  this ledger, preserving all other caller premises.

Closure here is relative to the emitted SSA definitions and their
execution semantics. Translation from source, lowering fidelity and
binding to linked bytes remain open. **Zero linked functions** have
a closed proof of this property.

### What the conditional Flow count means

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
All 645 functions still have open obligations. The separate transaction
below is outside the minimal build.

### Subsystem totals

The [scope manifest](../usecases/linux/packs/sweep.toml) partitions all C
inputs by source path. Flow and store columns count functions. For each
property, local and conditional function counts coincide. Flow closure
and both machine tiers for assembly are zero throughout.

| Scope | C units | Functions extracted | Flow local / conditional | Stores local / conditional | Stores closed | Sites extracted | Sites local |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| mm | 58 | 1,680 | 61 | 12 | 2 | 2,947 | 2,321 |
| fs | 95 | 2,224 | 168 | 36 | 12 | 3,255 | 2,193 |
| ipc | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| kernel/locking | 9 | 138 | 19 | 2 | 2 | 561 | 421 |
| kernel/sched | 4 | 672 | 73 | 9 | 4 | 1,285 | 1,009 |
| drivers | 88 | 2,386 | 6 | 22 | 12 | 1,171 | 1,074 |
| net | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| crypto | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| kernel/bpf | 60 | 2,544 | 106 | 38 | 14 | 2,901 | 2,130 |
| Other | 459 | 7,335 | 212 | 97 | 35 | 9,949 | 8,047 |
| Total | 773 | 16,979 | 645 | 216 | 81 | 22,069 | 17,195 |

## Minimal build and assembly accounting

| Input | Value |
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

The old cutoff omitted 1,288 instruction receipts, 233 empty compiler
barriers and 112 unresolved sites. Those 112 comprise 18 control-flow,
86 ISA contract, 3 privilege and 5 interrupt obligations. Every omitted
site also needs binary binding. The sweep checks the two disjoint parts
against the full stream at each tier and reconciles each part across
subsystems. Read `callbr_partition` under `assembly` or an individual
scope for both sets of tiers and the later sites' primary debt.

| Inline assembly sites | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Through first `callbr` or end of function | 20,436 | 15,907 | 0 | 0 |
| After first `callbr` | 1,633 | 1,288 | 0 | 0 |
| Full stream | 22,069 | 17,195 | 0 | 0 |

**Atomic ops = 0** counts the LLVM opcodes `atomicrmw`, `cmpxchg` and `fence`.
The sweep cross-checks these counts against Clang IR. It separately
finds zero `load atomic` and zero `store atomic` instructions in this build.
The LLVM counter excludes inline instructions.
Of 3,455 locked x86 templates, 3,453 have sequential instruction
proofs and two `cmpxchg16b` sites use the system interface. Concurrent
atomicity and ordering remain open.

The sweep groups the locked templates by extracted instruction kind.
The same sites have different proof obligations in the two rows below.
The sequential receipts cover 2,337 read-modify-write, 584 compare-exchange
and 534 exchange-and-add sites. None establishes atomicity under interference.
These counts are subsets of the 22,069 sites and do not increase that total.

| Property on locked inline sites | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Canonical sequential effects | 3,455 | 3,455 | 0 | 0 |
| Concurrent atomicity | 3,455 | 0 | 0 | 0 |

Of 12,308 sites with a memory clobber, 4,427 are empty compiler barriers,
7,710 have instruction certificates and 171 remain unresolved. Of the
locked templates, 3,247 also carry a memory clobber. These populations
overlap. A clobber constrains the compiler and alone cannot establish
device visibility.

| Assembly result | Through first `callbr` | Full stream |
| --- | ---: | ---: |
| Empty memory clobber | 4,194 | 4,427 |
| Empty register constraint | 70 | 75 |
| Sequential x86lean | 13,747 | 14,677 |
| System interface | 2,090 | 2,443 |
| LNSym | 0 | 0 |
| PrivAsmTCB | 335 | 447 |
| Total | 20,436 | 22,069 |

The assembly command counts 21,622 sites outside `PrivAsmTCB`. Its
coverage field includes 4,427 empty memory clobbers recognized by syntax.
For the stricter **LocallyCertified** column, the sweep requires each
site's canonical instruction references to resolve to audited theorems.
That leaves 17,195 sites backed by 209 distinct certificates. Of 5,457
functions with sites, 5,223 have no residual site in the assembly command's classification.

The sweep reads the solver's debt assignment for each residual site.
The first five rows partition all 447 residuals. The last row overlaps
every category because canonical replay leaves final binary binding open.

| Debt | Sites | Next obligation |
| --- | ---: | --- |
| ControlFlowLiftingDebt | 108 | Branching assembly and alternatives |
| IsaContractDebt | 305 | Operand constraints, decoding and remaining instruction effects |
| MissingInterruptSemantics | 8 | Interrupt acceptance and restore |
| MissingPrivilegeSemantics | 15 | Privileged register effects |
| MissingDeviceSemantics | 11 | Remaining device interactions |
| MissingBinaryBinding | 22,069 | Link final instruction bytes, operands and relocations |

## Separate historical transaction outside the build

The previously reported transaction has tiers 1 / 1 / 1 / 0. It was
excluded from this sweep and contributes to none of the totals above.

PCI is disabled in the minimal build. This extra translation unit uses
the existing generated headers and flags from `drivers/base/core.c` with
`-DCONFIG_PCI=1`, debug information and declaration emission. The driver
is outside the linked kernel. Its unmodified source has SHA-256
`5a9133fcebfadedcc61679532d9956c685d226ef1a342d24cbd45c6f68c5f722`.

The replay follows a successful non-read/write submission through the
queue, a handler unmapping the buffers, recording success, calling
`scsi_done` and advancing the consumer index, and removal
through shutdown and coherent ring-state reclamation. It follows LLVM
successors, resolves each inlined location against its own debug file,
and checks lock pointer and saved flag pairing. Returning paths through
the compiled helpers supply flag save, CLI, locked compare-exchange,
unlock and conditional STI evidence. The helper must return the saved
flags SSA value and use the lock argument for both compare-exchange
memory operands and the unlocking store. The pack identifies the interrupt
enable bit. The replay follows the test on that bit to both successors
and checks that a masked restore skips STI and rejoins the enabled path.
The replay treats nested masks
independently of software preemption. It checks the width, offset and
value of both doorbells, interrupt masking and the reset command.

For each compilation the replay resolves the configured DWARF members
and follows LLVM pointer operands back through loads and byte offsets.
It checks the indexed request descriptor, the producer and consumer
fields, the MMIO base, and both the pointer and DMA handle passed to
the allocator. Within a function these operations must agree on the
owner. The embedded private area is located from the host layout.
Both deletion runs must retain the same layouts and handler effects.

The [transaction execution](../solver/Solver/Certificate/Execution.lean)
emits Core labels for CPU and handler memory effects, release, posted
MMIO, autonomous descriptor fetch and completion write, IRQ raise,
delivery and reset acknowledgement. A second notification of the same
producer index adds no request. A mask write may leave an interrupt pending.
Detachment prevents later delivery. Device progress can occur between CPU
steps, even during a masked interval. The search fails on exhaustion.

Lean checks the original LLVM projection and two separately compiled
source deletions. A fourth check keeps the original code and changes
only the device response.

| Source | Machine result |
| --- | --- |
| Unmodified | All reachable fetches observe publication. A trace completes the handler and reclaims the region. No CPU, handler or DMA access overlaps the freed region. |
| Delete `dma_wmb()` | Replay fails. A reachable DMA read can fetch the descriptor before visibility. This violates publication ordering. |
| Delete the shutdown reset | Replay fails. A reachable DMA write overlaps the reclaimed region, directly refuting `noAccessAfterFree`. |
| Keep reset but acknowledge without draining | A pending write can reach freed memory even with the command present. |

The [descriptor memory proof](../solver/Solver/Certificate/Publication.lean)
uses the width of `PVSCSIRingReqDesc.context` from DWARF, checked against
the LLVM store. For this build the field spans eight bytes. The replay
treats the physical address as the start of the field and the payload
as a function from physical addresses to bytes. It leaves the actual
payload and initial memory arbitrary.

`Publication.stores_trace` realizes the field update with byte stores in
`Solver.Machine.Memory`. The device may publish dirty bytes in any order
between transaction actions. The release action must take a real
`dmaWmb` fence step, which requires the issuing CPU's queues to drain.
`Publication.fetch` proves that every byte in the device view equals the
payload at every matching reachable fetch. The proof uses the same
execution as `Publication.safe` and `Publication.complete`. The latter
constructs a schedule through completion, interrupt service and free.

The deletion checks also run on this execution. With the release removed,
`staleField` exhibits a fetch where the device still sees the original
byte and CPU memory holds the new value, for any changed byte in the field.
`resetField` and `noDrainField` delay a completion write across reclaim
and refute safety even with correct publication.

The two source mutations use scratch copies. The device variant tests a
trust assumption. None of these checks establishes an upstream defect.
The barrier deletion refutes ordered publication. Only the reset and
drain variants exhibit access after free.

### Which slot does the device fetch?

The submission walk takes the unsigned capacity check on the difference
between the request producer and completion consumer. The replay follows
the same producer load into the masked index, zero extension and descriptor
address. It checks the shift operand against the ring size field, the
consumer against the same ring state, and the address against the indexed
store. After the field write, the intact path executes the release, reloads
the producer through the same pointer and stores its wrapping increment.
Both source deletions must retain this operand chain, apart from the
deliberately removed release.

The [slot proof](../solver/Solver/Certificate/Slot.lean) uses the extracted
32-bit counter width, 128-byte descriptor stride and eight-byte field at
offset zero. For a defined shift and a passing guard, the masked slot is
outside the circular interval of outstanding indices. If the two producer
loads agree, the increment advertises this exact slot even when the
counter wraps. Given the PA and IOVA base bindings and space for the ring,
every fetched field byte fits in both address ranges without wraparound.

`indexedCycle` proves this result together with ordered submission, byte
visibility and retirement on the same memory execution. The
[projection proof](../solver/Solver/EndToEnd/Transport.lean) discharges
the projected order and retirement contract and the concrete read contract
using separate `ContractSatisfied` proofs. Their dependencies remain in
the ledger. In particular, `Slot.observations` requires a software proof
of producer stability at fetch. Seeing the same pointer twice cannot
discharge it. The successful completion trace contains an actual fetch.
`wrongSlot` uses that trace to refute the same property whenever the
increment advertises a different slot.

Actual counter values, the interpretation of the outstanding
interval, field address translation and device behavior remain binding
obligations. The guard checks the LLVM path. It provides no source-level
proof about signed shifts.

### Ordering on every execution prefix

The pack's `[order]` section lists required subsequences independently of
path selection. The [ordering checker](../solver/Solver/EndToEnd/Order.lean)
checks the history before each enabled action and at every reached state,
including terminal states. `choices_cover` proves that every CPU or device
step has a corresponding action with the same Core label. The proof keeps
an action walk for each trace, so a silent action can still be identified
in the projected execution. A fuel limit reached during replay fails the
check.

The [transaction proof](../solver/Solver/Certificate/Precedence.lean)
requires masking, locking, descriptor write, release, publication and
doorbell before a DMA fetch. A completion interrupt requires the fetch,
write and raise in order. Handler consumption additionally requires
delivery and the handler's own mask, lock and read. Reclamation requires
stop, mute, IRQ detachment, reset and acknowledgement. Shutdown can cancel
the request before completion.

`orderedCycle` proves `ContractSatisfied` for the intersection of this
order and the retirement contract on one execution. `dischargeJoint`
uses two implementation proofs for the same machine and initial state,
retaining their dependencies in `AllAssumptionsHold`. The retirement
proof uses `semantic_certificate_compose` for CPU and DMA safety and
`contract_discharge_sound` for the software implementation.

The three negative theorems refute that same combined contract. In
`releaseRejected` an enabled fetch has a prefix with no release fence.
In `resetRejected` and `noDrainRejected` a late write contradicts
retirement. The non-draining device **passes** the order check alone,
showing why acknowledgement order cannot establish quiescence.
The transaction records the checked policy and the four theorem names
under `order` and `ordered_retirement`.

### From the doorbell to the last access

The positive witness checks one schedule against the same CPU and device
successors used for safety. `completeCycle_sound` gives two Core traces
sharing one intermediate state. The first ends with a DMA read, a DMA
write and an IRQ raise while the CPU still masks delivery. In the second,
the foreground restores flags, the controller delivers the pending IRQ,
the extracted handler runs and teardown reaches reset acknowledgement
and reclaim. The witness establishes existence. Safety still quantifies
over every reachable interleaving of the projected program.

`retirement_satisfied` turns the one-step property into a
`ContractSatisfied` proof for a single allocation generation. Every
finite continuation after reclaim stays retired. No CPU, handler or
DMA access label in that suffix overlaps the region. Reuse as a new
allocation requires a new generation. `retirement_refined` uses
`dischargeWith` to replace the software premise with a proof of that
exact contract. Any dependencies of the proof remain in
`AllAssumptionsHold` alongside the independent device specification.

The [contract projection](../solver/Solver/EndToEnd/Transport.lean)
preserves each transaction label and pulls the contract back along the
state projection. The proof transfers the initial condition, step
guarantee, reachable postcondition and trace property. The memory
execution discharges the projected retirement premise with this
`ContractSatisfied` proof. Dependencies of a conditional implementation
remain in the combined ledger.

### Scope of the proof

For the projected instruction stream, `implementation` proves the precise
`ContractSatisfied` obligation and `device_spec` checks the response relation.
`possible_reachable` lifts successful witness searches to Core traces.
`delivery_eligible` checks the single routed vector against interrupt
eligibility and CPU masking.

The memory proof tracks only the selected field. It groups the byte
stores into one action, assumes other accesses leave the field alone,
and retains representative values in the outer transaction labels.
It does not establish atomicity of the machine store, visibility of other
descriptor members or a translation from a compiler clobber to a hardware
fence. The pack supplies the release interpretation. Field placement,
non-wrapping address ranges and disjointness from other storage remain
binding obligations.

For a concrete driver machine, `driver_no_access_after_free` composes CPU
and DMA invariants over the same reachable states. Its residual list
requires software refinement and a separate `deviceSpec`. The indexed
closure theorem `checkClosure_dischargeAll` removes a set of software
slots only when each has a `ContractSatisfied` proof for the exact
contract, machine and initial state. All other active premises remain,
including entries with the same name.

The [physical reclamation theorem](../solver/Solver/Certificate/Reclamation.lean)
adds an allocation accounting contract. It relates each physical byte
to the tracked allocation and requires the projection to reflect all CPU
and handler references and pending transfers at logical release.
Given that accounting, replay establishes the drain condition. Revoking
the mappings, flushing translation caches and freeing the pages then
gives a physical execution in `Solver.Machine.DMA`. Every finite hardware
continuation preserves isolation and the contents of those bytes,
including completions that can write memory without a new request.
This proves a sufficient teardown sequence. The Linux allocator's
implementation of that sequence remains open.

The slice tracks one coherent region, one request, one foreground CPU
and a non-nesting handler. Physical addresses and IOVAs are symbolic.
The program projection, path feasibility, access completeness, allocation
and translation binding, interrupt routing and flag restoration, device
ordering, reset drain and correspondence to linked bytes remain external.
The theorem does not establish closure for the Linux binary.

## Reproduce

With `--driver-pack`, the sweep compiles and replays the separate unit in
`$WORK/sweep/driver`, checks the input and proof digests, and includes
`transaction.tiers` in the summary. Omit that option for the minimal
build alone. The extra unit never contributes to the function or site
denominators. The `ir` field records the module digest and atomic
load and store counts.

Set SOURCE and BUILD to the existing Linux source and build directories.
Use an external scratch directory and a shared build lock.

```sh
export LAKE_JOBS=2
WORK=$(mktemp -d)
flock "$LOCK" lake build Solver EnvSpec Extractor Klean klean-extract klean-solve
lake env lean .klean/AxiomCheck.lean
python3 usecases/linux/scripts/sweep.py --source-dir "$SOURCE" --build-dir "$BUILD" \
  --work-dir "$WORK/sweep" --lock "$LOCK"
```

The default Flow property uses `tests/extractor/preempt.toml`. Pass
`--pack usecases/linux/packs/resources.toml` for a separate resource
sweep in a fresh directory. The subsystem boundaries stay the same.

The sweep checks function identities, cold and warm graph hashes, proof
counts, ordered site hashes and per-instruction receipts before writing
`summary.json`. Read `tiers` for functions, `flow_machine` for the proof
and residual categories, and `assembly.tiers` for sites.
Read `defined_stores.tiers` for the SSA property. The audited
`defined-stores.jsonl` records each unit, symbol, emitted definition digest,
tracked register set, block and access counts and residual categories.
Its SHA-256 for this run is
`83ce1c3b1dad403ec99ac6d89c6f0164854e6d57720e95992139c652955fd04f`.
Each entry in `scopes` carries all three sets of four-tier counts. The
`atomic_opcodes` breakdown must sum to `atomic_ops`. The assembly report
retains the category counts through and after the first `callbr`.
The per-scope `primary_debt` partition excludes `MissingBinaryBinding`,
which applies to every site. `locked_by_category` and
`memory_clobbers_by_category` are overlapping counts. The latter includes
nonempty assembly with a memory clobber. The sweep checks the compiler
barrier flag against the extracted constraints at each site.

The `assembly.locked_tiers` totals and `locked_kinds` entries separate
sequential effects from concurrent atomicity. The sweep reconciles the
scoped kinds with the extractor and the solver's site categories.

The transaction writes `paths.json` only after the Lean audit succeeds.
It records its own tiers, residual premises, field layouts,
`descriptor_field`, `descriptor_bytes`, CFG walks and digests for inputs,
generated LLVM modules and the temporary proof. Each run's `slot` records
the layout and SSA operands. The `indexed_publication` entry identifies
the checked theorem and its software dependency.
