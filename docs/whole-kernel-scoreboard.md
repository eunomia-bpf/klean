# Whole-kernel scoreboard

## Property-relative coverage

Measured 2027-01-01 UTC with Clang 19.1.7 and Lean 4.35.0 against
the minimal bootable build below. The function checks use `1327b9f`.
The assembly replay uses #219 on `b63097f` with the same ordered
input stream. Each row counts a separate property. A function can occur
in several rows. All five SSA rows count proofs about the emitted
function on `Klean.Llvm.Effect.Hardware.machine`. The linked row counts distinct
address ranges in the final executable. Its denominator differs from the
SSA and inline assembly inventories.

| Property and unit | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| [Bounded return and masked interrupt exclusion](../solver/Solver/Machine/Memory/Return.lean), linked entries | 16,435 | 607 | 607 | 607 |
| [Preemption balance](../tests/extractor/preempt.toml), functions | 16,979 | 3,402 | 3,402 | 0 |
| [Defined branch and switch selectors](../solver/Solver/EndToEnd/Dispatch.lean), SSA functions | 16,979 | 376 | 376 | 72 |
| [Write exclusion](../solver/Solver/EndToEnd/ReadOnly.lean), SSA functions | 16,979 | 1,545 | 1,545 | 1,545 |
| [Step bound](../solver/Solver/EndToEnd/StepBound.lean), SSA functions | 16,979 | 1,847 | 1,847 | 1,847 |
| [Defined shared stores](../solver/Solver/EndToEnd/DefinedStores.lean), SSA functions | 16,979 | 167 | 167 | 68 |
| [Read before write](../solver/Solver/EndToEnd/AccessOrder.lean), SSA functions | 16,979 | 101 | 101 | 101 |
| [Canonical sequential effects](../solver/Solver/EndToEnd/Instruction.lean), inline assembly sites | 22,069 | 21,677 | 15,814 | 0 |
| [Sequential write exclusion](../solver/Solver/EndToEnd/LinkedBlock.lean), linked x86-64 ranges | 16,435 | 1,833 | 1,833 | 1,833 |

- **Extracted** counts the complete input inventory for each property.
- **LocallyCertified** requires successful reflective replay and axiom audit.
  The sweep checks a binary discipline for preemption increments and
  decrements. Of 860 active functions, 645 passed, 102 released an unheld
  resource, 40 had conflicting states, 33 had conflicting exits and 40
  hit a forbidden held state in this projection. The other 16,119 functions
  have no explicit actions or declared interface in this pack. The call
  graph replay certifies 2,757 of those functions. The other 13,362
  receive no credit.
- **ConditionallyMachineVerified** requires a theorem on reachable states
  of one machine, with residual assumptions in its premises.
- **ClosedForProperty** requires transitive implementation, hardware and
  artifact obligations to be settled for the named property.

### Linked executable memory preservation

The minimal `vmlinux` has SHA-256
`b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b`.
Its 16,490 nonempty function symbols describe 16,435 distinct pairs of
virtual address and size. Aliases at the same range count once. The
[sweep](../solver/isa/linked.py) closed **1,833** complete straight-line
ranges for sequential memory preservation.
The disassembler supplied no complete candidate ending in a supported
transfer for 9,154 ranges. Lean rejected another 5,448 candidates, including
unsupported instructions and windows outside executable segments.

| Last instruction | Closed ranges | With work before the transfer, excluding ENDBR64 |
| --- | ---: | ---: |
| Near return | 747 | 607 |
| Direct jump | 1,086 | 871 |

GNU `readelf` supplies the inventory and `objdump` proposes instruction
lengths. Lean parses the ELF64 program headers with `Machine.Image`,
requires one executable file-backed segment via `Jit.Elf.backed` and
checks each window against loaded memory. The driver compares those bytes
with the disassembly. The kernel
checks each literal address, byte list and partition with `LinkedBlock.replay`.
The file digest and symbol inventory are external provenance. The loader
theorem applies to any parsed image with the recorded window.

Each proof starts a live CPU at that address with the window copied over
arbitrary x86 memory. Data, stack and instruction fetches use that same
store. A failed decode would allow arbitrary changes. The invariant
excludes that case, and `ContractSatisfied` proves every step preserves
the store and its flat byte projection. `ForwardSim` relates fetch to
the fixed instruction sequence. Both reach the same final state after
the recorded number of steps, including a possible terminal fault.
Each receipt has an empty residual list and passes the axiom audit.

The scope ends at the transfer. In particular, the jump destination has
no implied contract. This sequential result covers neither concurrent
interference nor translation, runtime patching, boot reachability,
successful return or source correspondence. No SSA or inline site
receives credit from a matching name.

### Defined branch and switch selectors

[Dispatch.verified](../solver/Solver/EndToEnd/Dispatch.lean) proves that
whenever the selected CPU reaches a conditional branch or switch with
no instructions left in the block, the selector evaluates to a word.
The theorem starts at `Effect.enter` with one word per parameter. It covers
every reachable state of `Hardware.machine` for arbitrary platform, device,
address binding and CPU, including other CPU steps and raw hardware steps.

Of 16,979 extracted functions, 11,896 contain at least one conditional
branch or switch. The 376 certified functions span 168 translation units,
1,940 blocks, 780 conditional branches and 66 switches. In 91 functions
the proof needs register facts on entry to a non-entry block. Counts
refer to syntax in the certified bodies, without assuming every block runs.

The [search](../usecases/linux/scripts/dispatch.py) propagates register
requirements backwards to a fixed point. Lean checks parameter bindings,
each instruction and every outgoing edge, including back edges, against
the emitted function. An overwrite drops the old fact unless the new
value is proved concrete. The sweep skips bodies with calls, unsupported
transfers or unresolved aggregate offsets. It gives no credit for branches
whose selectors depend on unproved results such as a loop-carried phi.

`View.frameLift_sound` lifts the register invariant to the selected CPU.
For 304 functions, `AllAssumptionsHold` retains a `softwareContract` requiring
`ContractSatisfied` for defined load results. On a reachable step that
resumes execution after a named load, the destination register must hold
a word. This covers both private and shared loads. The other 72 functions
have an empty residual list. `Verified.discharge` consumes the exact
selector contract for the same machine, entry and CPU while retaining
the load premise when needed and the caller's remaining obligations.

Closure here concerns only selector definedness on the emitted SSA.
The proof allows earlier faults and does not establish termination,
correct lowering of the source, or correspondence to linked instruction
bytes. **Zero functions are closed for this property on the linked kernel.**
Function counts for different properties can overlap.

| Selector definedness by scope | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| mm | 1,680 | 23 | 23 | 5 |
| fs | 2,224 | 44 | 44 | 10 |
| ipc | 0 | 0 | 0 | 0 |
| kernel/locking | 138 | 1 | 1 | 1 |
| kernel/sched | 672 | 20 | 20 | 2 |
| drivers | 2,386 | 43 | 43 | 7 |
| net | 0 | 0 | 0 | 0 |
| crypto | 0 | 0 | 0 | 0 |
| kernel/bpf | 2,544 | 76 | 76 | 22 |
| Other | 7,335 | 169 | 169 | 25 |
| Total | 16,979 | 376 | 376 | 72 |

### Write, progress and order contracts for emitted SSA

For these four properties the sweep checks every source unit, symbol
and canonical function hash against the extraction inventory.
It emits one SSA definition per candidate and audits a separate theorem for each applicable property. Functions with
unsupported instruction placeholders are excluded. Each receipt records
the definition digest, proof inputs and residual categories.

The [control projection](../solver/Solver/EndToEnd/SSA.lean) distinguishes
a step of the selected LLVM CPU from interference, even when the event
labels coincide. `View.frameLift_sound` lifts each control invariant to
reachable states. Other CPUs and devices may run between steps.
`Verified.discharge` consumes only the matching `ContractSatisfied` proof
at the same entry, preserving the caller's remaining obligations.

- **Write exclusion** covers 1,545 functions in 348 units. Every selected
  step preserves physical memory and its metadata. MMIO reads can still
  change device state.
- **Step bounds** cover 1,847 functions in 377 units. Lean checks a budget
  for each block against the emitted body length and every successor.
  The largest entry budget is 98. Erasing the counter preserves executions.
  The bound counts only steps by this invocation. It gives no scheduling,
  return or fault-freedom guarantee.
- **Defined stores** cover 414 stores in 167 functions. A backwards
  register analysis proposes the invariant checked at every assignment.
  The CPU cannot request a shared poison store or add poison marks to RAM.
  For 99 functions, `AllAssumptionsHold` still requires the exact
  `softwareContract` for defined results of relevant loads. The other
  68 need no load premise. Order or progress proofs cannot supply it.
- **Access order** covers 101 functions containing both loads and stores.
  Lean checks a set of block entries reachable after a store, including
  back edges. After a RAM or MMIO write, no later step by this invocation
  issues a RAM or MMIO read. Visibility and device drain remain open.

Closure here ends at the emitted SSA definition. The sweep does not
establish faithful lowering from the source or binding to linked bytes.

### What the conditional Flow count means

The two proofs establish the same `Flow.balance` contract. The counts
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
bindings. Preemption balance remains open on the linked kernel.

### Subsystem totals

The [scope manifest](../usecases/linux/packs/sweep.toml) partitions C
inputs by source path. Flow local and conditional counts coincide. Frame
proofs form a subset of Flow. Empty scopes have no compiled C inputs.

| Scope | C units | Functions | Flow | Frame proofs | Sites | Sites local | Sites conditional |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| mm | 58 | 1,680 | 246 | 185 | 2,947 | 2,933 | 2,267 |
| fs | 95 | 2,224 | 385 | 217 | 3,255 | 3,237 | 2,600 |
| ipc | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| kernel/locking | 9 | 138 | 29 | 10 | 561 | 560 | 456 |
| kernel/sched | 4 | 672 | 187 | 114 | 1,285 | 1,284 | 1,046 |
| drivers | 88 | 2,386 | 286 | 280 | 1,171 | 1,167 | 698 |
| net | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| crypto | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| kernel/bpf | 60 | 2,544 | 676 | 570 | 2,901 | 2,891 | 2,302 |
| Other | 459 | 7,335 | 1,593 | 1,381 | 9,949 | 9,605 | 6,445 |
| Total | 773 | 16,979 | 3,402 | 2,757 | 22,069 | 21,677 | 15,814 |

For the following four properties the local and conditional counts coincide. Only the
defined-store property has a smaller closed count.

| Scope | Write exclusion | Step bound | Stores conditional | Stores closed | Access order |
| --- | ---: | ---: | ---: | ---: | ---: |
| mm | 90 | 113 | 8 | 2 | 6 |
| fs | 132 | 170 | 33 | 11 | 17 |
| ipc | 0 | 0 | 0 | 0 | 0 |
| kernel/locking | 6 | 9 | 2 | 2 | 0 |
| kernel/sched | 54 | 72 | 9 | 4 | 7 |
| drivers | 153 | 194 | 19 | 11 | 17 |
| net | 0 | 0 | 0 | 0 | 0 |
| crypto | 0 | 0 | 0 | 0 | 0 |
| kernel/bpf | 292 | 314 | 24 | 11 | 19 |
| Other | 818 | 975 | 72 | 27 | 35 |
| Total | 1,545 | 1,847 | 167 | 68 | 101 |

### Bounded return with masked interrupts

The [linked return sweep](../solver/isa/linked_return.py) counted 16,435
distinct entry addresses among 16,490 defined function symbols in the
minimal x86-64 `vmlinux`. The executable SHA-256 was
`b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b`.
The 607 closed entries have 155 different byte strings. Aliases count once.
No SSA function or inline assembly site receives credit by name.

GNU `readelf` proposes extents. `Image.parse` and `Jit.Elf.backed` select
file-backed candidates. The [kernel replay](../solver/Solver/Machine/Memory/Linked.lean)
uses a tree of packed natural literals containing the complete input file.
It reads the ELF64 header and load map, checks executable coverage and
compares each reported byte with `Image.fetch` on the loaded image.
[Decoding](../solver/Solver/Machine/Memory/Leaf.lean) consumes the whole
span through a final near return. Each accepted body has at least one
instruction besides ENDBR64 and RET. Conflicting extents, stores, stack
pointer writes and unsupported encodings receive no credit.

[Leaf.verified](../solver/Solver/Machine/Memory/Return.lean) starts a live
CPU with a canonical return address on its stack. The predecoded invocation
preserves ISA memory, physical memory, memory queues and IF. At every
retirement before RET, RIP plus the remaining byte count is the end of
the span. RET reaches the original stack target and increments RSP by eight.
The instruction count bounds retirements on every finite trace, and an
uninterrupted execution attains it. Requests may become pending at any
boundary. Starting with IF clear and an empty service stack, the full
controller permits delivery and return on other CPUs while the selected
CPU stays ineligible for delivery.

The theorem has no residual software or binary binding premise. It uses
fixed virtual link addresses for instruction fetch and arbitrary x86 ISA
memory for data and stack reads. The file input, symbol inventory and
processor semantics remain trust boundaries. The result excludes runtime
text rewrites, translation faults, external memory writes, execution of
handler code, scheduling progress and reachability from boot.

The whole-build sweep records `linked_return` when the executable is
present. To reproduce just this row after building, run

```sh
flock "$LOCK" .lake/build/bin/klean-solve asm --linked-return "$BUILD/vmlinux" \
  --json "$WORK/linked-return.json"
```

The receipt records the checked addresses, aliases and bytes. Its SHA-256 is
`3f035c77eaf5c458f7d7e9e35b23fda1f8b3c089ceaadd8d80ab5f5e51455d56`.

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

The old cutoff omitted 1,309 instruction receipts, 233 empty compiler
barriers and 91 unresolved sites. Those 91 comprise 18 control-flow,
65 ISA contract, 3 privilege and 5 interrupt obligations. Every omitted
site also needs binary binding. The sweep checks the two disjoint parts
against the full stream at each tier and reconciles each part across
subsystems. Read `callbr_partition` under `assembly` or an individual
scope for both sets of tiers and the later sites' primary debt.

| Inline assembly sites | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Through first `callbr` or end of function | 20,436 | 20,135 | 15,115 | 0 |
| After first `callbr` | 1,633 | 1,542 | 699 | 0 |
| Full stream | 22,069 | 21,677 | 15,814 | 0 |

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
| Canonical sequential effects | 3,455 | 3,455 | 3,453 | 0 |
| Concurrent atomicity | 3,455 | 0 | 0 | 0 |

Of 12,308 sites with a memory clobber, 4,427 are empty compiler barriers,
7,727 have instruction certificates and 154 remain unresolved. Of the
locked templates, 3,247 also carry a memory clobber. These populations
overlap. A clobber constrains the compiler and alone cannot establish
device visibility.

| Assembly result | Through first `callbr` | Full stream |
| --- | ---: | ---: |
| Empty memory clobber | 4,194 | 4,427 |
| Empty register constraint | 70 | 75 |
| Sequential x86lean | 13,776 | 14,708 |
| System interface | 2,095 | 2,467 |
| LNSym | 0 | 0 |
| PrivAsmTCB | 301 | 392 |
| Total | 20,436 | 22,069 |

The assembly command and sweep agree on 21,677 locally certified sites.
Of these, 17,250 reference 218 distinct instruction certificates. Another
4,427 match one audited empty barrier template. Of 5,457 functions with
sites, 5,242 have no residual site in the assembly command's classification.

The sweep independently rechecks site keys, lowering, canonical bytes
and machine proofs. Of 15,814 conditional results, 11,387 direct sites
use 88 distinct effects lifted by `Instruction.replay` to contracts on
the issuing CPU. The `binaryBinding` premise requires dispatch, bytes,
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
The first five rows partition all 392 residuals. The last row overlaps
every category because canonical replay leaves final binary binding open.

| Debt | Sites | Next obligation |
| --- | ---: | --- |
| ControlFlowLiftingDebt | 108 | Branching assembly and alternatives |
| IsaContractDebt | 255 | Operand constraints, decoding and remaining instruction effects |
| MissingInterruptSemantics | 8 | Interrupt acceptance and restore |
| MissingPrivilegeSemantics | 10 | Privileged register effects |
| MissingDeviceSemantics | 11 | Remaining device interactions |
| MissingBinaryBinding | 22,069 | Link final instruction bytes, operands and relocations |

## Reproduce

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

When `$BUILD/vmlinux` exists the sweep includes `linked` in its report.
To replay just the linked property after building, use a fresh directory.

```sh
flock "$LOCK" .lake/build/bin/klean-solve linked "$BUILD/vmlinux" --work-dir "$WORK/binary"
```

`linked.jsonl` records addresses, symbol aliases, widths, bytes, exit
kinds and theorem names. Its SHA-256 is
`9097df63b31d5016536946c1181b03e9a74365056f53cdd1383ff75ba6464fda`.
`summary.json` also records the digest of `LinkedReplay.lean`.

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
is `dd1761e0a4469c902dad8d0c172dbaac7414bec4d1b16409cc5519343a824ede`.
The `read_only`, `step_bounds`, `defined_stores` and `access_order` entries
give SSA tiers and receipt digests. Their JSONL file names use hyphens in
place of underscores. Each `scopes` entry reports all seven sets of tiers.
`assembly.machine` records the direct and barrier references and proof shard digests. The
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
