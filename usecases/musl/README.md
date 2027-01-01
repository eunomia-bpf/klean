# musl 1.2.5 shared libc

This sweep uses the [unmodified release](https://musl.libc.org/releases.html)
and the x86-64 shared-library target, including the dynamic linker. Nothing
is installed. The pin records the release date, archive URL and SHA-256.

## Reproduce

Use x86-64 Linux, Python 3.12+, GNU Make, Clang, LLVM tools including
`llvm-mc`, `flock`, and the repository's pinned Lean toolchain. From the
repository root with the Lean libraries and both public commands built, run

```sh
python3 usecases/musl/ci/smoke.py
target=$(mktemp -d)
usecases/musl/scripts/fetch-and-verify.sh "$target"
```

The offline smoke runs the same checkers on ten freestanding functions.
It checks write exclusion for a byte-swapping read, access ordering for
a population count between a load and a store, and the rejection of a
read after a write.
It includes a missing release, a syscall interface and two byte buffers.
A byte copy closes access ordering while retaining a load assumption for
the defined-store property. The smoke also links nine assembly entries
as a freestanding executable and a shared object. Changing a loop load
to a store removes the loop and all three dependent return proofs.
A caller spills a quadword and makes a call two levels deep. Moving
its spill one byte across the return slot loses that frame proof.
Adding a store only to the innermost SSA function removes both caller
pairs while leaving the binary frames intact. The direct
jump to the loop still reaches the same entry. A conditional branch leading to a store
retains a first-transfer proof only. A clobbered return slot pointer, a
store after a call and an indirect jump stay open. A relocation into code
fails replay. A duplicate source definition prevents pairing. A second
fixture checks a negative integer return, a direct tail jump, a call
with a literal first argument and a system entry in both ELF formats.
Changing the call argument or syscall number changes the verified value
and removes its SSA match and export. A store or unknown accumulator
input blocks the system entry proof.

The full command checks the archive before unpacking, configures an
out-of-tree build with `CC=clang CFLAGS="-g -fno-discard-value-names"` and
`--disable-static`, then builds `lib/libc.so`. Clang's `-MJ` fragments
and the assembler pipelines from the build log are reconciled with every
musl object in the link command. To replay an existing build into a fresh
report directory, run

```sh
python3 usecases/musl/scripts/sweep.py --build-dir "$target/build" \
  --work-dir "$target/replay"
```

Both commands accept `--lock FILE` for shared replay. The default lock is
local to the report. Keep the build, archive and source at their original
paths. Clang records the absolute build directory. Replay checks that
directory, compares the source tree with the archive and regenerates
textual IR from the compilation database. `summary.json` records input and IR
digests. The directory also contains layouts, source-qualified call and
assembly records, per-property receipts and the full gap inventory.

## Linked bytes

The linked sweep measured **1,086 LinkedBinaryClosed** among 1,840 distinct
function entry addresses in `.text`, with **535 SSA pairs**. These are
unions across properties. The unmodified shared object has SHA-256
`cf328dd024800c022991f639ee914b5c3da0cd071dba9d7d851f0a12b899f752`.

The previous sweep counted 624 entries and 501 pairs. The new checks
add **413 conditional branches** and **49 direct calls** at addresses
without a prior proof. These observations end at the first transfer.
The through-return count remains **254**. Another **253** entries have
stack-window proofs allowing a cut before SYSCALL and **117** have
only a direct jump proof. The stricter property of unchanged data
memory through return holds at 187 entries.

### Through-return frames

The push-only property allows a data-memory change only by a quadword
push at the current stack pointer minus eight. It holds for every
finite instruction prefix through the outer near return, including a
faulting return. An invocation that has yet to return can take another
checked step. The stronger rows below overlap.

| Linked property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
|---|---:|---:|---:|---:|
| Writes confined to quadword pushes | 1,840 | 219 | 219 | 219 |
| Data memory unchanged | 1,840 | 187 | 187 | 187 |
| Data memory unchanged and bounded steps | 1,840 | 74 | 74 | 74 |

The 74 bounded leaves retain the original proof. Of these, 21 take
one step, 52 take two and one takes three. Graph replay adds 113
read-only entries and 32 entries allowing pushes. Of those 32, 21
have direct calls in the checked graph. Each caller includes its
callee bytes and the continuation after the call. Both successors
of a conditional transfer must close. A back edge reuses the invariant
at its destination. This proves safety even for an unbounded loop.

The 30 standalone assembly inputs are listed with their object symbols
in `linked.assembly_symbols`. The same checker closes `__tlsdesc_static`
as a bounded leaf and `__tlsdesc_dynamic` with pushes. The transfer
proofs below cover system entry for `__restore_rt`, `__set_thread_area`
and `__unmapself`, plus the jump in `dlsym`. Across the assembly inputs,
12 distinct symbol addresses have a proof. For `memcpy`, `memmove` and
`memset`, replay checks both possible next PCs and unchanged data
memory through the first branch. The copy or fill itself remains open.
Aliases at one address count once.

The sweep pairs **149** read-only entries with unambiguous emitted SSA
definitions, including 69 leaves and 80 graphs. All 149 definition
digests also occur in the read-only SSA receipts.
Each pair proves that a selected CPU step on the SSA side and any
linked instruction prefix preserve any relation on SSA physical
memory and ISA data memory. This compares memory
effects only. Other CPUs and devices can still change memory. Entries
allowing pushes receive no read-only pairing credit.

### Stack windows and nested calls

| Stack-window property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
|---|---:|---:|---:|---:|
| Through the outer return | 1,840 | 254 | 254 | 254 |
| With at least one syscall cut | 1,840 | 253 | 253 | 253 |

The 254 through-return graphs include all 219 push-only proofs.
Of these 254 graphs, 56 contain direct calls, 25 reach at least two
nested calls and five reach three. Of the 253 graphs with syscall
cuts, 27 contain calls and two reach two levels. A graph may contain
paths that are infeasible for any given input. Replay checked 15,482
instruction and context pairs in all, with up to 1,346 in one graph.

The stack checker proves that each byte outside a reported window
below entry RSP keeps its initial value at every finite prefix. For a
window of size `peak`, the window consists of entry RSP minus offsets
1 through `peak`, modulo 2⁶⁴. The checker infers a sufficient window.
Minimum stack requirements and allocation remain open.

The graph key includes the stack offset and all live continuation
slots. A direct call writes the actual return PC. Every subsequent
push, call or RSP-relative scalar store must miss every byte of each
live slot. An inner return must read the saved word at the right RSP.
Both conditional successors are checked. A loop back edge reuses the
same invariant, including the continuation stack. A return graph
checks through the outer RET. A graph with a syscall cut stops
immediately before the fetched `0f 05` on that path. This does not
establish syscall execution or the behavior of the handler.

The sweep adds **56 SSA pairs** for the stack-window property,
including 19 with two or more levels of calls, such as `getenv`,
`strchr` and `wcsstr`. For return graphs without a strict read-only
pair, the sweep replays the SSA call graph with symbolic direct
imports. Lean checks the transitive bodies for write exclusion and relates each selected
SSA step, including calls and returns, to every linked prefix outside
the window. The paired theorem compares memory effects. It does not
establish corresponding call sequences, argument values or results.

### Values at the first control transfer

| Linked observation | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty | SSA pairs |
|---|---:|---:|---:|---:|---:|
| System entry number and continuation | 1,840 | 166 | 166 | 166 | 162 |
| Direct jump destination and unchanged RSP | 1,840 | 152 | 152 | 152 | 148 |
| Constant integer return and stack pop | 1,840 | 42 | 42 | 42 | 32 |
| Conditional successors and stack window | 1,840 | 503 | 503 | 503 | 0 |
| Direct call, saved continuation, RDI and stack window | 1,840 | 54 | 54 | 54 | 32 |

Rows overlap with the frame proofs. The checker fetches each instruction
at the current RIP and constructs an execution of exactly the reported
length. The first three rows preserve ISA data memory. The last two
permit writes inside a checked stack window below the incoming RSP.

- For `SYSCALL`, the event and RAX carry the verified number. With
  EFER.SCE enabled, execution enters kernel mode at LSTAR, RCX holds
  the rebased continuation and RSP is unchanged. The SSA check selects
  the entry-block inline statement by index and evaluates its fixed
  accumulator input for arbitrary register contents.
- For a near return with a canonical saved address, the machine pops
  that address and returns a constant in RAX. A paired literal return
  evaluates to the same low bits at the LLVM integer width.
- For a direct jump to a function entry, the proof computes the
  canonical destination from the signed displacement and preserves
  RSP. Pairing checks the first SSA call in the entry block and its
  named call event against an unambiguous symbol at the destination.
- For a conditional branch, the proof bounds RIP to the taken target
  or the fallthrough PC. Neither successor body needs to close.
- For a direct call, the proof establishes the target PC, the exact
  continuation on the stack and a constant first integer argument in
  RDI. Pairing checks the destination symbol and the first operand
  of the first direct call in the emitted entry block.

The SSA observation is local to the selected statement. Reachability of
the SSA site, agreement on other arguments, execution after the transfer
and handler behavior remain open. The separate inline-assembly ledger
below measures full site contracts and receives no credit for a number
match alone.

`linked.json` stores the original frame counts under `tiers` and the
five first-transfer counts under `boundary`. The `frame` section
separates `through_return` and `syscall_cut`. Frame nodes record
the PC, unsigned modular offset from entry RSP, live slot offsets
and return words, and the fetched bytes. The SSA image lists the
definition digests and symbolic dependency indices.
Each boundary receipt lists the exact instruction slices. Its `value`
is the runtime target PC for jumps, branches and calls, or the accumulator
for returns and syscalls. For branches and calls, `next_pc` is the
fallthrough or continuation. `LinkedBinaryClosed` counts distinct
addresses with any of these proofs. `paired_entries` counts addresses
with at least one corresponding SSA observation.

The sweep exports paired calls and system entries by symbol in
`summary.json` under `linked.implementation_boundaries`. Use the parent
ELF digest, load bias and receipt digest to identify the replay.
Each entry includes the runtime PC, continuation, instruction slices,
SSA unit, definition digest, site and theorem. A call also includes
the stack window and RDI. Symbol attribution is external to the proof.

The 194 exports include 162 system entries and 32 direct calls.
For `_Exit`, replay checks system entry 231 (`exit_group`). For `write`,
it checks a direct call to `__syscall_cp` with RDI equal to 1 and a
16-byte stack window. This establishes the request at the helper
boundary. Execution of the helper, the kernel write and observable
output remain open. A downstream replay must check its own linked
bytes and symbol bindings, which can differ in a static executable.

### Replaying the linked image

To run linked replay with the existing SSA snapshot, use GNU readelf,
objdump and the built solver. Omit both snapshot options for binary-only checks.

```sh
.lake/build/bin/klean-solve asm --linked "$target/build/lib/libc.so" \
  --load-bias 0x400000 --ssa-dir "$target/replay/ir" \
  --snapshot-build "$target/build" --json linked.json
```

The same command accepts a freestanding x86-64 ET_EXEC with bias zero.
A separate binary-only sample of a Linux 7.4 ELF used every 236th
entry in ascending address order, starting with the first and stopping
at 64 of the 15,116 addresses. The same checker closed 33 entries,
including 22 conditional transfers and 14 through-return stack windows.
These counts overlap and apply only to that sample.

The runtime reader uses PT_LOAD and PT_DYNAMIC. For libc it checked that 65
relative, 15 global-data and 6 jump-slot relocations avoid executable
bytes. Their values can vary arbitrarily. This proves no resolution
policy for a dynamic linker. The proof does not follow PLT calls.

The reader supplies the file projection and symbol addresses. The
disassembler proposes instruction lengths. Lean fetches executable
windows, decodes them, checks the graph in the kernel, audits each
theorem and proves it applies to every accepted layout with those
windows. Each graph receipt records runtime PCs, byte slices and the
call context. Leaf receipts retain 14 bytes of decoder lookahead.
File I/O, symbol attribution and the digest are outside the kernel.

The sequential machine uses a fixed code mapping and arbitrary initial
ISA data memory. A direct call pushes its real continuation. The callee
must preserve that word and restore the stack pointer for its return.
Direct tail jumps can cross symbols. Recursive call sites, unresolved
indirect targets and unsupported instructions stay open. The push property
does not prove stack allocation, stack-pointer balance, address
translation, fault freedom, return-target validity or C equivalence.
Concurrent code patching is outside the execution semantics.

## Forward SSA replay

The forward and reference searches used the same pinned IR snapshot.
The extractor recognized 816 lifetime starts and 861 ends for direct
whole-object stack allocations. An end marks the private block as
poisoned and prevents private writes. A restart clears initialization.
Nine starts and nine ends outside the fragment remain calls. Shared
accesses still use the hardware interface. These results do not prove
lifetime safety or that a stack address never escapes.

On this layout, 939 pointer-to-integer and 169 integer-to-pointer casts
use an address map with checked inverse bindings. A successful full-width
round trip preserves allocation and offset. Smaller integers retain the
low address bits. The search makes no range inference from a packed
block identifier. It also recognizes 407 equal-width scalar bitcasts
that preserve payload and poison. Six unsupported bitcasts remain open.

```sh
.lake/build/bin/klean-solve flow --work-dir "$target/replay/ir" \
  --snapshot-build "$target/build" --cutpoints cutpoints.json
```

The forward worklist intersects definite words and unions possible
prior writes at joins and back edges. For selectors that lose facts
at joins, it retries with the [edge interval checker](../../tests/summary/README.md).
That checker reads phi inputs from a common predecessor snapshot.
Lean checks the emitted facts and edge budgets. The budget proof recovers missing credit
from the current control state and combines the bound with a satisfied
contract for that same invocation. Ordinary external calls, loads
needed for selector definedness and unproved phi results earn no
credit. Ranking covers acyclic graphs and internal scalar intrinsics.

| Forward property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
|---|---:|---:|---:|---:|
| Defined selectors | 1,843 | 103 | 103 | 103 |
| Defined shared stores | 1,843 | 18 | 18 | 18 |
| No read after write | 1,843 | 30 | 30 | 30 |
| Step bound | 1,843 | 244 | 244 | 244 |

Compared with the previous published forward run, selector closure
rose from 15 to 103 and step bounds from 240 to 244. Defined stores
fell from 19 to 18. Pointer conversions no longer inherit a definite
word from integer truncation. The tables include changes to the
underlying searches since that run. Counts overlap across properties.

## Whole-build reference search

Debian Clang 19.1.7, x86_64-pc-linux-gnu, Lean 4.35.0. Of 1,347 linked
musl objects, 1,317 came from C and 30 from standalone assembly. The
extractor parsed all 1,843 LLVM definitions across those C units, with
86,269 operations and zero unknown opcodes. Standalone assembly inputs
are listed in `standalone_assembly` and have no LLVM function certificates.
This includes the assembly implementations of memcpy, memmove and memset.
Aliases do not count as additional definitions.

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
|---|---:|---:|---:|---:|
| Resource balance | 1,843 | 425 | 425 | 0 |
| Read-only execution | 1,843 | 199 | 199 | 199 |
| Step bound | 1,843 | 244 | 244 | 244 |
| Defined shared stores | 1,843 | 42 | 42 | 18 |
| No read after write | 1,843 | 30 | 30 | 30 |
| Inline assembly sites (Ubuntu Clang 19.1.7 replay) | 914 | 661 | 34 | 0 |
| Fixed buffer bounds | 4 | 4 | 0 | 0 |

The resource and inline assembly rows retain the earlier measurements.
Rows overlap. Each SSA property is checked against the emitted function on
`Klean.Llvm.Effect.Hardware.machine`. Closure here covers that property at
LLVM level only. Equivalence of the emitted SSA to the linked ELF and correctness of the C
implementation remain open. For example, `memcmp` has a read-only receipt.
This says nothing about the validity of its input ranges. Of 42 defined-store
receipts, 24 retain a software contract on loads.

The bounds row covers the four declared network byte readers and writers
(`ns_get16`, `ns_get32`, `ns_put16`, `ns_put32`). The local checker verifies
byte offsets and initialization on projected traces assuming live objects
with the specified input prefixes. There is no machine binding for these
traces.

Flow checked 44 of 94 active CFGs, with 44 hits on warm replay. The 50
inconclusive cases split into 36 unsupported conditions, 8 releases without
a held resource, 4 exit conflicts and 2 state conflicts. The other 1,749
functions were inactive under the pack. Of those, 381 have separate
call-frame preservation proofs. Active proofs retain control-flow binding
and block-effect contracts. Frame proofs retain binary binding. The pack
tracks resource classes, so this does not establish lock object identity.

Of the inline sites, 5 empty memory clobbers have no instruction theorem.
All 914 lack binary binding. Replaying the 914 sites with fixed
accumulator support leaves 252 `IsaContractDebt` and 1 `ControlFlowLiftingDebt`.
The 504 syscall sites use seven input layouts and one instruction encoding.
The syscall pack identifies the assumed register interface. Separate Lean
certificates check the number operand against each layout and prove the
entry event under the register binding, fetch and enablement premises.
Exception delivery, the handler and the return path remain external.

## SSA coverage gaps

Each SSA property has a `*-gaps.jsonl` file keyed by source unit and
function. Its rows and the receipts with empty residuals partition the
1,843 definitions. The sweep checks this partition and reports the counts
in `ssa.<property>.gaps` in `summary.json`.

For defined stores and access ordering, we group functions without a
proof plan by calls or external effects first, then by missing memory
operations. We count plans dropped during SSA emission separately from
checked receipts with outstanding assumptions.

| Gap | Defined shared stores | No read after write |
|---|---:|---:|
| Call or external effect | 1,553 | 1,536 |
| No store | 207 | 216 |
| No load | — | 28 |
| Store source or shape | 38 | — |
| Access order or control flow | — | 30 |
| SSA emission | 3 | 3 |
| Residual load contract | 24 | 0 |
| Total open | 1,825 | 1,813 |

Step bounds remain open for 1,599 functions. The search accepts scalar
stores and needs an acyclic control-flow graph. Its three largest gaps
are `asm syscall` (212), `asm mov %fs:0,$0` (67) and control flow (46).
See `step-bounds-gaps.jsonl` for the full inventory.

### Top ten read-only gaps

For each of the 1,644 functions without a read-only receipt, count the
first operation outside the search fragment in printed IR order. Calls
are grouped by callee and inline assembly by template. A store may be
intentional. These counts measure search coverage and imply no defect.
Ties are ordered by label. See `ssa.read_only.gaps` in `summary.json`
and `read-only-gaps.jsonl` for all groups and function identities.

| First gap | Functions |
|---|---:|
| `store` | 257 |
| `asm syscall` | 205 |
| `asm mov %fs:0,$0` | 59 |
| `call llvm.memset.p0.i64` | 43 |
| `call ___errno_location` | 37 |
| `call llvm.va_start.p0` | 36 |
| `call llvm.fabs.f32` | 32 |
| `call __syscall_cp` | 30 |
| `asm lock ; cmpxchg $3, $1` | 22 |
| `call __lock` | 22 |

The former first gaps for lifetime starts, pointer-to-integer casts and
bitcasts went from 328, 192 and 100 to 1, 0 and 1. Most of the affected
functions now reach another gap. The reference checks closed 19 more
read-only properties and 19 more step bounds than the earlier run.
