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

The offline smoke runs the same checkers on 21 freestanding functions
in two translation units. Three callers import a byte reader or a byte
writer. Reading before clearing closes access ordering. Clearing first
leaves it open. The smoke also checks that the report rejects stale
identities, missing call targets and extra credit for supporting bodies.
It checks write exclusion for a byte-swapping read, access ordering for
a population count between a load and a store, and the rejection of a
read after a write.
Four callers branch on a shifted value. The shift count comes from
a local mask, a direct call, or one of two constant function tables.
Only the table that permits a shift by 32 leaves the selector open.
The smoke also changes return bounds, dependencies, targets and counts
to check that the summary rejects stale receipts.
It includes a missing release, a syscall interface, an FS-relative load
and two byte buffers.
A byte copy closes access ordering while retaining a load assumption for
the defined-store property. The smoke also links nine assembly entries
as a freestanding executable and a shared object. An indexed load
followed by a return earns a two-step bound. Reversing that load into
a store removes the proof. Changing a loop load
to a store removes the loop and all three dependent return proofs.
A caller spills a quadword and a 16-byte XMM register before a nested
call. Moving either spill one byte into the return slot loses that
frame proof. Redirecting a floating-point conversion from RAX to RBX
keeps the stack window but loses register restoration.
Leaving eight bytes allocated at the outer RET also loses the proof,
even though the saved address is intact.
The callee saves RBX, clears it, calls the loop and restores RBX.
Changing its POP destination to RCX keeps all five stack-window
proofs but loses register restoration for the callee and its caller.
Replaying the executable with unchanged inputs reproduces the JSON
byte for byte.
Adding a store only to the innermost SSA function removes both caller
pairs while leaving the binary frames intact. The direct
jump to the loop still reaches the same entry. A store on one branch,
a clobbered return slot pointer, a store after a call and an indirect
jump stay open. A relocation into code fails replay.
A duplicate source definition prevents pairing. A second fixture checks
a negative integer return, a direct tail jump and two system entries in
both ELF formats. One wrapper ties its second input to the output. Changing
the syscall number to the first argument keeps the binary observation
and removes its SSA match. A store or unknown accumulator input blocks
the binary proof.

The full command records the archive's SHA-256 as provenance metadata
only, alongside the pinned value, without blocking unpacking on a
mismatch, then configures an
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

Binary-only replay at bias `0x400000` closed at least one property
for **748 of 1,840 distinct entries** in a fresh Clang 19.1.7 build.
The [SIMD stack graphs](#simd-instructions-in-stack-graphs) add 122
entries to the previous 626, which include the two
[copy receipts](#copy-receipts-at-runtime-addresses).

The earlier paired sweep measured **624 LinkedBinaryClosed** among 1,840 distinct
function entry addresses in `.text`, with **501 SSA pairs**. These are
unions across properties. The unmodified shared object has SHA-256
`cf328dd024800c022991f639ee914b5c3da0cd071dba9d7d851f0a12b899f752`.

Of the 624 entries, **254** have through-return stack-window proofs.
Another **253** have stack-window proofs that permit a cut before
SYSCALL. The remaining **117** have only a first-transfer proof for a
direct jump. The earlier sweep counted 515 entries and 455 pairs.
Through-return memory coverage rose from 207 to 254 entries and from
145 to 203 pairs. The stricter proof of unchanged data memory
through return covers 187 entries.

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
| Data memory unchanged and bounded steps | 1,840 | 141 | 141 | 141 |

Replaying the leaf checker on the same ELF retained all 74 earlier
bounds and added 67, including `isalpha`, `htonl` and `ns_get32`.
The 141 leaves cover 1,399 instruction bytes and 535 instructions,
with bounds of 1 to 20 steps including the return. All 67 additions
also passed read-only graph replay, so the union stays at 187
read-only entries. Of these, 46 still need graph replay.

The leaf checker tries prefixes of each 15-byte fetch in increasing
length using the same exact-slice decoder as graph replay. It accepts
the first decoded instruction only if it is a checked scalar operation
or a near return. Lean proves that every issued step executes the
instruction decoded from precisely the consumed bytes at RIP.

Graph replay also covers 32 entries allowing pushes. Of those 32, 21
have direct calls in the checked graph. Each caller includes its
callee bytes and the continuation after the call. Both successors
of a conditional transfer must close. A back edge reuses the invariant
at its destination. This proves safety even for an unbounded loop.

The 30 standalone assembly inputs are listed with their object symbols
in `linked.assembly_symbols`. The same checker closes `__tlsdesc_static`
as a bounded leaf and `__tlsdesc_dynamic` with pushes. The transfer
proofs below cover system entry for `__restore_rt`, `__set_thread_area`
and `__unmapself`, plus the jump in `dlsym`. The linked copy replay
below checks two more entries through return. The full fill routine and
execution through a syscall handler remain open. Aliases at one address
count once.

The earlier SSA sweep paired **147** read-only entries with unambiguous
emitted definitions. Its split of 69 leaves and 78 graphs predates the
shared decoder. Examples include
`memcmp`, `strcmp`, `strlen` and `wcslen`. Of these pairs, 135 match
the exact definition digests of the earlier read-only snapshot.
Each pair proves that a selected CPU step on the SSA side and any
linked instruction prefix preserve any relation on SSA physical
memory and ISA data memory. This compares memory
effects only. Other CPUs and devices can still change memory. Entries
allowing pushes receive no read-only pairing credit.

### Register restoration and indirect jump

Scanning the complete linked `.text` finds one record restore at
`0x79260`. The same receipt covers the entire 37-byte `longjmp`
assembly region, one of 26 nonempty standalone regions. The symbol is
unsized. This separate property leaves the entry and SSA counts above
unchanged.

From a running CPU at the first instruction, the proof constructs 11
sequential steps through the indirect jump. RAX receives the low 32 bits
of the incoming RSI, zero-extended, with zero replaced by one. RBX, RBP,
R12 through R15 and RSP receive the seven successive quadwords starting
at entry RDI. All other general-purpose registers and local data memory
are unchanged. If the quadword at entry RDI + 56 is canonical, the CPU
remains running with that RIP. Otherwise the model stops at the jump.

The proof checks the executable mapping and bytes against the complete
file. It assumes immutable text and uses local ISA data memory. It does
not establish that a matching save produced the record, that the
destination is executable, or that execution there resumes a valid C
continuation. Translation, fault delivery and interference remain open.

```sh
image="$target/build/lib/libc.so"
python3 extractor/elf/extract_asm_regions.py "$image" > "$target/text.jsonl"
lake env lean --run tests/binary/check.lean --restore "$image" \
  "$target/text.jsonl" > "$target/Restore.lean"
lake env lean "$target/Restore.lean"
```

### Backward byte copy

In the reference ELF, the `.text` scan finds one `STD`, `REP MOVSB`,
`CLD` sequence at `0x7933c` inside `memmove`. Replay checks
the executable mapping and all four bytes against the complete file.
This fragment does not add a whole-function proof to the counts above.

At `STD`, the selected CPU must be running with RCX equal to the byte
count `n`. RDI and RSI must equal `base + n - 1` modulo 2⁶⁴ for the
destination and source respectively. The destination must start at or above the source
and its exclusive end must be at most 2⁶⁴. Overlap and equal addresses
are allowed. The proof constructs `n + 3` sequential steps, including
the zero-count REP exit. Each destination byte then equals its original
source byte, and all other data bytes are unchanged. RCX is zero, DF
is clear, RDI and RSI are one byte below their bases modulo 2⁶⁴, and
all other general-purpose registers are unchanged.

### Overlap test through return

The same `--backward` scan checks a second receipt for all 37 bytes from
`0x79320` through `RET` at `0x79344`. This receipt starts with the destination
in RDI, the source in RSI and the byte count `n` in RDX. The selected CPU
must be running. The proof derives the branch from the carry flag after
the unsigned comparison of `dst - src` with `n`.

* When `src ≤ dst < src + n`, execution falls through. The destination
  must end at or below 2⁶⁴ (exclusive end) and miss every byte of the
  saved return address. That address must be canonical. The proof derives
  RCX and both last-byte pointers, applies the descending copy proof,
  then checks the result calculation and the stack pop. After `n + 12`
  steps, every destination byte equals its original source byte. All
  other bytes are unchanged. RAX holds the original destination, RIP
  holds the original return address, RSP has advanced by eight and DF is
  clear. RCX is zero. RDI and RSI are one byte below their original
  values modulo 2⁶⁴. All remaining general-purpose registers are unchanged.
* Otherwise, including `n = 0`, the source must end at or below 2⁶⁴ and
  the jump target must be canonical. Four steps reach the decoded target
  (`0x792ec` here) with data memory, DF and every general-purpose register
  except RAX unchanged. This receipt stops at the target. The forward
  replay below follows the jump through return.

Both receipts use immutable instruction bytes and local ISA data memory.
They exclude address translation, faults and concurrent interference.
The two receipts overlap and leave the whole-function counts unchanged.

```sh
image="$target/build/lib/libc.so"
python3 extractor/elf/extract_asm_regions.py "$image" > "$target/text.jsonl"
lake env lean --run tests/binary/check.lean --backward "$image" \
  "$target/text.jsonl" > "$target/Backward.lean"
lake env lean "$target/Backward.lean"
```

### Forward string transfers

The linked replay checks each fragment against executable bytes in the
complete reference ELF. Three sites occur in forward copy and fill code.

| Link address | Instruction sequence | Iterations |
|---|---|---|
| `0x79310` in `memcpy` | REP MOVSQ | RCX |
| `0x79318` in `memcpy` | MOVSB, DEC EDX, JNE back | positive EDX |
| `0x793ef` in `memset` | REP STOSQ | RCX |

A fourth receipt at `0x7933d` describes REP MOVSB **if DF is clear**.
The preceding STD in `memmove` sets DF, so the forward theorem cannot
establish that path. None of these fragments adds a whole-function proof.

Each theorem starts at the indicated instruction with a running CPU
and clear DF. Source and destination spans must fit without wrapping.
For a copy, they may overlap if the destination starts at or below the
source. Each destination byte then equals its original source byte.
A fill repeats the low accumulator element in little-endian order and
places no condition on RSI. All bytes outside the destination are unchanged.

The sequential machine takes `n + 1` steps for REP, including the
zero-count exit, or `3 * n` for a counted loop with a canonical back
edge. It reaches the next instruction with the counter zero. The proof
uses fixed instruction bytes and local ISA data memory.

### Copy receipts at runtime addresses

The `asm --linked` sweep checks two entry contracts through return at the
selected load bias. It discovers candidates from the first instruction
of each distinct entry, including zero-sized assembly symbols. The
search respects the proposed extent and stops at the next entry.
Lean checks every decoded instruction and branch displacement. The
dispatch proof includes both bodies and checks the exact runtime
destination, even when the target appears later in the inventory.
The proof holds for every accepted layout with those executable
windows and all relocation values that the layout permits.

The `copy.forward` and `copy.move` tiers in `linked.json` count the
two properties separately. Each entry's `copy.chunks` lists its
instruction bytes. A move also records `copy.target`, the runtime PC
of the forward entry. Both properties contribute to the union by
entry address. Neither supplies an SSA pair.

On the binary-only run above, `memcpy` at runtime PC `0x4792ec`
and `memmove` at `0x479320` were the only new entries. Every prior
receipt was unchanged. LLVM disassembly independently agreed on all
30 instruction boundaries and 87 bytes. The through-return stack
count stayed at 254. This run used the following SHA-256 digests.

| Artifact | SHA-256 |
|---|---|
| `lib/libc.so` | `99fb308dc35fb7e61312955f6dfe1dc66cbe678a0fa93079e40fd7b06c2d338d` |
| `linked.json` | `e308a7069053f2afcab0eb0c931c3c6e6053a812f9d67d937b5af49103473ede` |

```sh
.lake/build/bin/klean-solve asm --linked "$target/build/lib/libc.so" \
  --load-bias 0x400000 --json linked.json
```

The copy fixture puts an unsized overlap dispatch before a forward
copy with two aliases. Both ELF formats yield two distinct entries.
Moving the conditional jump one byte into the forward body removes
only the dispatch proof. Changing REP MOVSQ to REP STOSQ removes both.
A same-named scalar SSA definition earns no pair. The shared-object
replay checks byte-for-byte report stability and rejects a report
whose dispatch target no longer matches the forward entry.

### Forward copy and overlap dispatch through return

The separate `--forward` scan also checks the two entries at link addresses.
The full `.text` scan and a scan of the three string objects in a fresh Clang
19.1.7 build gave the same theorem statements. This build of musl 1.2.5
had SHA-256 `c8331ac15f6e40f18312d21eb5edbbfb17eb007a090957a4b95ad0ef23c77e18`.
The checker matches decoded instructions independently of names.

* At `0x792ec` (`memcpy`), the 50-byte sequence saves the destination
  in RAX. If the length is at least eight, it copies up to seven bytes
  to align the destination. It then copies whole quadwords and uses
  the low three bits of the remaining length to control the byte loop.
  The destination may start at or below the source or entirely beyond
  the source range.
* At `0x79320` (`memmove`), the 37-byte dispatch sequence accepts
  arbitrary overlap. Lean verifies the signed jump displacement against
  the forward entry in the same loaded ELF. The descending path takes
  `n + 12` steps. The other path takes four steps plus the forward copy.

For length `n`, let `k` be the number of alignment bytes, zero for
`n < 8`, and let `m = n - k`. The forward entry takes three setup steps
for a short copy or `5 + 4*k` otherwise. The remaining instructions take
`6 + floor(m/8) + 3*(m mod 8)` steps, including the REP exit and RET.
A zero-length copy returns in nine steps without copying any bytes.

Both proofs start with a running CPU, clear DF, RDI and RSI pointing
to the destination and source, and RDX holding the length. Neither span
may wrap. The destination must miss all eight saved return bytes and the
saved PC must be canonical. At return, each destination byte equals its
original source byte and all other bytes are unchanged. RAX holds the
original destination, RIP holds the saved PC, RSP advances by eight,
RCX is zero and DF is clear. Registers other than RAX, RCX, RDX, RDI,
RSI and RSP are unchanged.

These are sequential executions with immutable instruction bytes and
local ISA data memory. Address translation, faults, concurrent interference
and C equivalence remain open. The four fragment proofs remain separate
from entry coverage.

```sh
image="$target/build/lib/libc.so"
python3 extractor/elf/extract_asm_regions.py "$image" > "$target/text.jsonl"
lake env lean --run tests/binary/check.lean --forward "$image" \
  "$target/text.jsonl" > "$target/Forward.lean"
lake env lean "$target/Forward.lean"
```

### Saving a continuation through return

The full linked `.text` scan and a separate scan of the 26 nonempty
assembly regions produced the same receipt for the 43 bytes at
`0x79288` in `setjmp`. This entry has no function size. It is counted
separately from the linked frame and SSA totals above.

The proof starts with a running CPU and a canonical return address
at entry RSP. The 64 bytes at entry RDI must miss all eight bytes of
that return slot. After 12 sequential steps, the record contains the
following quadwords from the entry state.

| Offset from RDI | Value |
|---|---|
| 0, 8, 16, 24, 32, 40 | RBX, RBP, R12, R13, R14, R15 respectively |
| 48 | RSP + 8 |
| 56 | Return address read at RSP |

All other data bytes are unchanged. RET reaches that original address,
RSP advances by eight and RAX is zero. All general-purpose registers
except RAX, RDX and RSP retain their entry values. This uses immutable
instruction bytes and local ISA data memory. Address translation,
concurrent writes and the validity of a subsequent nonlocal jump
remain open.

```sh
image="$target/build/lib/libc.so"
python3 extractor/elf/extract_asm_regions.py "$image" > "$target/text.jsonl"
lake env lean --run tests/binary/check.lean --save "$image" \
  "$target/text.jsonl" > "$target/Save.lean"
lake env lean "$target/Save.lean"
```

### Resuming a saved continuation

The [paired replay](../../solver/Solver/Binary/Resume.lean) found one
matching pair in the reference ELF. Scanning all of `.text` and scanning
the 26 nonempty assembly regions separately gave the same pair. The
two unsized entries still count separately from the frame and SSA totals.

| Property | Extracted pairs | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
|---|---:|---:|---:|---:|
| Restore the saved continuation across a caller trace | 1 | 1 | 1 | 0 |

Under the save premises above, 12 steps from `0x79288` return zero.
Suppose a subsequent trace on the same byte machine reaches `0x79260`
on the same running CPU. At that point RDI must point to the original
record and its eight quadwords must equal their values just after the
save returned. The trace may change the original return slot, stack
pointer and saved registers.

Lean then constructs 11 more steps through the indirect jump. RIP and
RSP equal their values just after the first return. RBX, RBP and R12–R15
equal their values at save entry. RAX holds the low 32 bits of RSI at
restore entry, zero-extended and with zero replaced by one. The restore
leaves local data memory unchanged. The proof joins all three traces and
checks both instruction sequences against the same loaded ELF.

The caller still owes reachability of the restore and preservation of
the record. The proof assumes immutable text and local ISA data memory.
Stack lifetime, address translation, interference and C semantics remain
open.

```sh
image="$target/build/lib/libc.so"
python3 extractor/elf/extract_asm_regions.py "$image" > "$target/text.jsonl"
lake env lean --run tests/binary/check.lean --resume "$image" \
  "$target/text.jsonl" > "$target/Resume.lean"
lake env lean "$target/Resume.lean"
```

### Stack windows and nested calls

The earlier paired sweep produced the following counts.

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
push, call or RSP-relative store must miss every byte of each live
slot. An inner return must read the saved word at the right RSP.
Both conditional successors are checked. A loop back edge reuses the
same invariant, including the continuation stack. A return graph
checks through the outer RET. A graph with a syscall cut stops
immediately before the fetched `0f 05` on that path. This does not
establish syscall execution or the behavior of the handler.

For graphs without syscall cuts, `LinkedStack.Verified.terminal` proves
that a finite execution unable to issue another instruction has either
stopped on a SIMD instruction or executed the outer RET. At that RET,
if the word at entry RSP is canonical, the CPU
is running with RIP equal to that original word and RSP equal to entry
RSP plus eight. A noncanonical word stops the model with RSP still at
its entry value. Replay checks the same `peak < 2^63` bound as discovery,
so the writable window excludes all eight bytes of the caller word
even across address wraparound. This leaves termination, exception
delivery and execution at the caller open.

The sweep adds **56 SSA pairs** for the stack-window property,
including 19 with two or more levels of calls, such as `getenv`,
`strchr` and `wcsstr`. For return graphs without a strict read-only
pair, the sweep replays the SSA call graph with symbolic direct
imports. Lean checks the transitive bodies for write exclusion and relates each selected
SSA step, including calls and returns, to every linked prefix outside
the window. The paired theorem compares memory effects. It does not
establish corresponding call sequences, argument values or results.

### SIMD instructions in stack graphs

On an unmodified Clang 19.1.7 build of musl 1.2.5 at bias `0x400000`,
SIMD support added **128 stack graphs**. Of these, 107 check through
the outer return and prove callee-saved register restoration. The other
21 include a syscall cut. Of the new graphs, 37 contain a direct call.
The largest, `tanh`, has 558 instruction and context pairs.
Six entries already had a first-transfer proof, so the union gained
122 distinct addresses.

The binary-only replay retained all 507 earlier stack graphs. All
25,281 instruction and context pairs matched LLVM disassembly.

| Property | Earlier graphs | Added with SIMD | Total |
|---|---:|---:|---:|
| Stack window through return | 254 | 107 | 361 |
| Stack window with a syscall cut | 253 | 21 | 274 |
| Callee-saved registers at outer return | 254 | 107 | 361 |

Replaying the 128 new graphs using instruction lengths from LLVM objdump
checked all 9,799 instruction and context pairs against the same ELF.
Its SHA-256 was
`14c44f8d1245e9b8c857e71de4a00e868e4765f6ab3e3c2cc81b43e7a4ea0a17`.

The stack checker follows the shared decoder's SSE moves, arithmetic,
comparisons, logical operations and conversions. A move or conversion
that writes a general-purpose register must preserve RSP. If it writes
RBX, RBP or R12–R15, the entry value must already be saved for the
restoration proof. An XMM spill needs a constant displacement from RSP.
The proof checks both quadwords of a 16-byte spill against the window,
live return addresses and tracked register saves.

Replay checks the fallthrough path even when an instruction can fault.
A stop in the ISA model, for example on a misaligned MOVAPS or an
unmasked floating-point exception, keeps RIP at that instruction and
retains the call context. The memory guarantee includes the stopping
step. Register restoration applies only at the outer RET. The proofs
leave exception delivery, numerical accuracy and termination open.

### Callee-saved registers

Replaying the archived `linked.json` for the reference shared object
proved register restoration for **all 254 through-return entries**.
The replay checked 13,440 instruction and context pairs. Of the 254
graphs, 62 contain a PUSH of at least one callee-saved register and
56 contain direct calls. The sets overlap. These proofs strengthen
existing entries, so the count of distinct closed addresses stays at
624. The archived report has SHA-256
`04d0382c7465dc65448cc886952f922386bb437256eddff4e55c44fcd4fcaddd`.

For each through-return graph, the checker follows the entry values of
RBX, RBP and R12–R15. After a PUSH the checker tracks the saved value
in an eight-byte slot below the initial RSP. A nested save of the same
register leaves the original slot live. The checker tests every byte
written by a store, PUSH or CALL against live slots. A POP from the
original slot into the corresponding register restores the value.

All incoming paths to a given instruction and call context must agree
on each value's location. At the outer RET the six registers must hold
their entry values, including when the return address faults. This is
a safety property of finite executions. It leaves termination and
other ABI obligations open. Syscall cuts receive no restoration credit.

### Values at the first control transfer

| Linked observation | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty | SSA pairs |
|---|---:|---:|---:|---:|---:|
| System entry number and continuation | 1,840 | 166 | 166 | 166 | 162 |
| Direct jump destination and unchanged RSP | 1,840 | 152 | 152 | 152 | 148 |
| Constant integer return and stack pop | 1,840 | 42 | 42 | 42 | 32 |

The 32 return pairs overlap the 147 read-only pairs. Twelve jump
pairs overlap the 56 additional stack-window pairs. The 162 system
entry pairs and 136 remaining jump pairs add 298 distinct addresses.

The same ELF pass checks a second property on straight-line sequences.
The proof fetches each instruction at the current RIP. It constructs
an execution of exactly the reported length, proves that every finite
trace is a prefix of it and preserves the ISA data memory at every step.
The final instruction determines the observation.

- For `SYSCALL`, the event and RAX carry the verified number. With
  EFER.SCE enabled, execution enters kernel mode at LSTAR, RCX holds
  the rebased continuation and RSP is unchanged. The `pairedNumber`
  proof checks the ordered constraints of the supplied assembly site
  and its entry-block call. It selects the unique
  i64 input fixed or tied to RAX, and evaluates that literal for every
  SSA register state. The linked trace reaches a state where RAX has
  that value and the machine fetches `0f 05` at RIP from physical memory.
  The following step applies the architectural syscall transition.
- For a near return with a canonical saved address, the machine pops
  that address and returns a constant in RAX. A paired literal return
  evaluates to the same low bits at the LLVM integer width.
- For a direct jump to a function entry, the proof computes the
  canonical destination from the signed displacement and preserves
  RSP. Pairing checks the first SSA call in the entry block and its
  named call event against an unambiguous symbol at the destination.

The SSA observation is local to the selected statement. Argument
equivalence, reachability of the SSA site, execution after a transfer
and handler behavior remain open. The separate inline-assembly ledger
below measures full site contracts and receives no credit for a number
match alone.

The zero-based `boundary.ssa.number_operand` identifies the checked
input in each such receipt. The weaker `pairedEntry` can still
report the original first-input observation for layouts outside this
subset. It carries no `number_operand`. Both are counted once under
`boundary.paired.syscall`.

`linked.json` stores the original frame counts under `tiers` and the
three first-transfer counts under `boundary`. The `frame` section
separates `through_return` and `syscall_cut`. The `callee_saved` tiers
count a subset of `through_return`. Each frame receipt has a matching
boolean flag. `frame.simd_graphs` counts the frames marked `has_simd`
across both exit policies. Frame nodes record the PC, unsigned modular offset
from entry RSP, live slot offsets
and return words, and the fetched bytes. The SSA image lists the
definition digests and symbolic dependency indices.
Each boundary receipt lists
the exact instruction slices. Its value is the runtime destination PC
for a tail jump and the accumulator value otherwise. `LinkedBinaryClosed`
counts distinct addresses with any of these proofs. `paired_entries`
counts addresses with at least one corresponding SSA observation.

### Replaying the linked image

To run linked replay with the existing SSA snapshot, use GNU readelf,
objdump and the built solver. Omit both snapshot options for binary-only checks.

```sh
.lake/build/bin/klean-solve asm --linked "$target/build/lib/libc.so" \
  --load-bias 0x400000 --ssa-dir "$target/replay/ir" \
  --snapshot-build "$target/build" --json linked.json
```

The same command accepts a freestanding x86-64 ET_EXEC with bias zero.
The runtime reader uses PT_LOAD and PT_DYNAMIC. It checked that 65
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

The SSA and gap tables below record the reference run before support
for direct scalar intrinsics in the read-only and access-order checkers
and in the reference step-bound search. Forward ranking already handled
these calls. Defined-store search still excludes them.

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
| Defined selectors | 1,843 | 15 | 15 | 15 |
| Defined shared stores | 1,843 | 19 | 19 | 19 |
| No read after write | 1,843 | 30 | 30 | 30 |
| Step bound | 1,843 | 240 | 240 | 240 |

These are separate searches over the same emitted SSA. The forward
receipts include all 225 earlier step bounds plus 15 more. Compare
`cutpoints.jsonl` by source unit and function. Counts overlap both
within and across the tables.

## Cross-function SSA replay

The sweep runs `flow scc` three times on the same IR. The first pass checks
write exclusion and step bounds. The second uses `--memory` to check
defined stores and access ordering. The third uses `--dispatch` to
check return values and branch selectors. To replay these checks, run

```sh
.lake/build/bin/klean-solve flow scc --work-dir "$target/replay/ir" --json scc.json
.lake/build/bin/klean-solve flow scc --memory --work-dir "$target/replay/ir" --json scc-memory.json
.lake/build/bin/klean-solve flow scc --dispatch --work-dir "$target/replay/ir" --json scc-dispatch.json
```

On the unmodified 1.2.5 build with Debian Clang 19.1.7, the first two passes
covered the same 1,843 definitions in 1,317 C units. The graph had
1,840 strongly connected components, including 21 recursive components.
The table compares closed properties with the per-function search on
this same snapshot. The older reference search below used an earlier
version of the solver.

| Property | Per-function | SCC | Both | SCC only | SCC roots with imports |
|---|---:|---:|---:|---:|---:|
| Read-only execution | 189 | 241 | 189 | 52 | 46 |
| Step bound | 234 | 251 | 234 | 17 | 11 |
| Defined shared stores | 18 | 21 | 18 | 3 | 2 |
| No read after write | 30 | 32 | 30 | 2 | 2 |

For example, `secure_getenv` imports `getenv` in the read-only proof.
The access-order proofs for `dirname` and `wcstok` include calls to
string readers. Five additional bodies support access-order proofs
without earning coverage of their own. The search fragments differ
even on leaves, which accounts for the six read-only additions without
imports.

In `summary.json`, `scc.properties` records each theorem, its counts,
the overlap and the source file and function for each difference.
The sweep matches every graph row to its IR path, module contents and
definition header. Shared receipts must agree on the emitted definition
digest. The per-function gap files still describe the local search.

The SCC machine executes emitted SSA bodies with symbolic imports.
Physical pointer binding and correspondence with linked code remain
open. These counts do not contribute to `LinkedBinaryClosed`.

### Scalar returns and branch selectors

The sweep checks the rows of `scc-dispatch.json` against the source inventory
and regenerates the candidate tables from the IR to compare call targets,
dependencies, intervals and totals. Only replayed proofs contribute to the
following three lists in `summary.json`. Each list identifies functions by
source unit and name.

- `scc.defined_return.functions` records the inclusive range of each
  referenced scalar implementation's successful returns. A null upper
  bound means that the proof establishes a defined word without a numeric
  bound. It gives no termination guarantee.
- `scc.dispatch.functions` lists proofs that reached branch and switch
  choices are stable under poison refinement. These proofs may use
  direct callee summaries.
- `scc.symbolic_dispatch.functions` lists additional callers that use
  symbolic table imports. Each SSA register has its own `return_ranges`
  entry covering all its possible callees. The runtime binding of the
  table remains an assumption.

For both selector lists, `also_forward` records whether the forward
checker independently covered the same definition in `cutpoints.jsonl`.
Keep the counts separate. A callee return proof alone gives no selector
credit to its callers.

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
| Read-only execution | 1,843 | 180 | 180 | 180 |
| Step bound | 1,843 | 225 | 225 | 225 |
| Defined shared stores | 1,843 | 42 | 42 | 18 |
| No read after write | 1,843 | 30 | 30 | 30 |
| Inline assembly sites | 914 | 749 | 122 | 0 |
| Fixed buffer bounds | 4 | 4 | 0 | 0 |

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
All 914 lack binary binding. On the same extracted stream, checking
the 88 `mov %fs:0,$0` loads raised local coverage from 661 to 749 and
conditional machine coverage from 34 to 122. Comparing the two site
mappings left 164 `IsaContractDebt` and 1 `ControlFlowLiftingDebt`,
with no newly unsupported sites.

The canonical load is `movq %fs:0, %rcx` (`64488b0c2500000000`).
Lean decodes those bytes and proves that the instruction reads a
quadword at the current FS base into RCX, advances RIP by nine bytes
and preserves data memory. The compiler's choice of register and the
corresponding executable bytes remain external. This proof also leaves
open whether the load returns a valid thread pointer.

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
| Call or external effect | 1,553 | 1,553 |
| No store | 207 | 207 |
| No load | — | 28 |
| Store source or shape | 38 | — |
| Access order or control flow | — | 22 |
| SSA emission | 3 | 3 |
| Residual load contract | 24 | 0 |
| Total open | 1,825 | 1,813 |

Step bounds remain open for 1,618 functions. The search accepts scalar
stores and needs an acyclic control-flow graph. Its three largest gaps
are `call llvm.lifetime.start.p0` (336), `ptrtoint` (201) and `bitcast`
(101). See `step-bounds-gaps.jsonl` for the full inventory.

### Top ten read-only gaps

For each of the 1,663 functions without a read-only receipt, count the
first operation outside the search fragment in printed IR order. Calls
are grouped by callee and inline assembly by template. A store may be
intentional. These counts measure search coverage and imply no defect.
Ties are ordered by label. See `ssa.read_only.gaps` in `summary.json`
and `read-only-gaps.jsonl` for all groups and function identities.

| First gap | Functions |
|---|---:|
| `call llvm.lifetime.start.p0` | 328 |
| `ptrtoint` | 192 |
| `store` | 148 |
| `bitcast` | 100 |
| `asm syscall` | 68 |
| `asm mov %fs:0,$0` | 54 |
| `call ___errno_location` | 28 |
| `asm lock ; cmpxchg $3, $1` | 22 |
| `call __lock` | 22 |
| `call __lockfile` | 18 |
