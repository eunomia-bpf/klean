# Whole-kernel scoreboard

## Property-relative coverage

Measured 2027-01-01 UTC with Clang 19.1.7 and Lean 4.35.0. The extractor, local
Flow rules and assembly checks are from `eb818a2`. The Flow replay combines
[Flow.verified](../solver/Solver/EndToEnd/Flow.lean) and
[CallFrame.balanced](../solver/Solver/EndToEnd/CallFrame.lean). Each column counts
evidence for the property and unit in that row. Zero means no proof at
that tier was produced. Function and instruction site counts
have different units and must be read separately.

| Property and unit | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Minimal build, [preemption balance](../tests/extractor/preempt.toml), functions | 16,979 | 3,402 | 3,402 | 0 |
| Minimal build, defined branch and switch selectors, emitted SSA functions | 16,979 | 376 | 376 | 72 |
| Minimal build, canonical sequential instruction effects, inline assembly sites | 22,069 | 17,198 | 0 | 0 |

- **Extracted** counts parsed LLVM functions and inline assembly sites
  from the compilation database.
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
bindings. No function is closed for the linked kernel.

### Flow and assembly subsystem totals

The [scope manifest](../usecases/linux/packs/sweep.toml) partitions all C
inputs by source path. Flow and assembly are measured independently.
The frame column is a subset of both Flow proof columns. No Flow function
or assembly site has a closed proof, and no assembly site has a conditional proof.
An empty scope has no compiled C input.

| Scope | C units | Functions extracted | Functions local | Functions conditional | Frame proofs | Sites extracted | Sites local |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| mm | 58 | 1,680 | 246 | 246 | 185 | 2,947 | 2,321 |
| fs | 95 | 2,224 | 385 | 385 | 217 | 3,255 | 2,193 |
| ipc | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| kernel/locking | 9 | 138 | 29 | 29 | 10 | 561 | 421 |
| kernel/sched | 4 | 672 | 187 | 187 | 114 | 1,285 | 1,009 |
| drivers | 88 | 2,386 | 286 | 286 | 280 | 1,171 | 1,074 |
| net | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| crypto | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| kernel/bpf | 60 | 2,544 | 676 | 676 | 570 | 2,901 | 2,130 |
| Other | 459 | 7,335 | 1,593 | 1,593 | 1,381 | 9,949 | 8,050 |
| Total | 773 | 16,979 | 3,402 | 3,402 | 2,757 | 22,069 | 17,198 |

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
| Through first `callbr` or end of function | 20,436 | 15,910 | 0 | 0 |
| After first `callbr` | 1,633 | 1,288 | 0 | 0 |
| Full stream | 22,069 | 17,198 | 0 | 0 |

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
| Sequential x86lean | 13,750 | 14,680 |
| System interface | 2,090 | 2,443 |
| LNSym | 0 | 0 |
| PrivAsmTCB | 332 | 444 |
| Total | 20,436 | 22,069 |

The assembly command counts 21,625 sites outside `PrivAsmTCB`. Its
coverage field includes 4,427 empty memory clobbers recognized by syntax.
For the stricter **LocallyCertified** column, the sweep requires each
site's canonical instruction references to resolve to audited theorems.
That leaves 17,198 sites backed by 211 distinct certificates. Of 5,457
functions with sites, 5,224 have no residual site in the assembly command's classification.

The sweep reads the solver's debt assignment for each residual site.
The first five rows partition all 444 residuals. The last row overlaps
every category because canonical replay leaves final binary binding open.

| Debt | Sites | Next obligation |
| --- | ---: | --- |
| ControlFlowLiftingDebt | 108 | Branching assembly and alternatives |
| IsaContractDebt | 302 | Operand constraints, decoding and remaining instruction effects |
| MissingInterruptSemantics | 8 | Interrupt acceptance and restore |
| MissingPrivilegeSemantics | 15 | Privileged register effects |
| MissingDeviceSemantics | 11 | Remaining device interactions |
| MissingBinaryBinding | 22,069 | Link final instruction bytes, operands and relocations |

## Reproduce

The `ir` field records the module digest and atomic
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
`summary.json`. Read `tiers` for Flow, `dispatch.tiers` for selector
definedness and `assembly.tiers` for instruction effects.
`dispatch.jsonl` lists the source unit, function, IR hash, emitted function
digest, block entry facts, residual categories and branch and switch counts
for every audited selector proof. The receipt file SHA-256 is
`a6143b1af7069df1b4c1beb8143e96a99c96f9e26f62e98b8868f27a665f450e`.

`flow_machine` and `call_frames` give the separate proof counts and residual
categories. The latter records digests of the replay and `frames.jsonl`,
which maps graph indices to source units, symbols, IR hashes and callees.
The cold and warm cache counts cover only the local invariant path.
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
