# Linux 7.4 subsystem verification

The unmodified x86-64 minimal build contains **22,069** inline assembly
occurrences in **5,457** source-qualified functions. The Lean kernel checked
**14,278** linked effects (**64.70%**), including **9,965** distinct nonempty
instruction addresses. All 12,427 earlier receipts retain their source
identity, PC, bytes, family and width. All **1,851** additions have bytes.

| Measure | Earlier report | After #1430 | Current |
| --- | ---: | ---: | ---: |
| Extracted | 22,069 | 22,069 | 22,069 |
| LocallyCertified | 21,735 | 21,769 | 21,820 |
| PrivAsmTCB | 334 | 300 | 249 |
| ConditionallyMachineVerified | 15,818 | 15,818 | 17,086 |
| ClosedForProperty | 10,732 | 12,427 | 14,278 |
| Nonempty linked | 6,419 | 8,114 | 9,965 |
| Empty linked barriers | 4,313 | 4,313 | 4,313 |

PR #1430 superseded the 334 remaining and 10,732 closed sites from
PR #1266 with 300 remaining and 12,427 closed. The current replay reduces
the remaining count to 249 and closes 14,278 sites.

The property is **the canonical sequential effect at instruction entry**.
The machine tier includes 15,818 direct proofs and 1,268 linked call
transfers. Of the 7,791 occurrences outside the closed tier, 2,808 have a
machine proof, 4,734 have only a local certificate and 249 retain a local
obligation. Sites after the first `callbr` count in the same inventory.
Standalone assembly, LLVM atomic opcodes and Flow graphs have separate counts.

## Subsystem inventory

The three debt columns count `PrivAsmTCB` at the same checkpoints as above.
The first reduction removed 12 in `fs` and 22 in Other. All 51 subsequent
discharges are in Other. Each row's current local certificates and remaining
debt sum to the extracted total.

| Source prefix | Extracted | Earlier debt | #1430 debt | Current debt | Local | Machine | Closed | Nonempty |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `mm` | 2,947 | 14 | 14 | 14 | 2,933 | 2,510 | 2,208 | 1,632 |
| `fs` | 3,255 | 18 | 6 | 6 | 3,249 | 2,924 | 2,715 | 1,690 |
| `kernel/locking` | 561 | 1 | 1 | 1 | 560 | 505 | 481 | 342 |
| `kernel/sched` | 1,285 | 1 | 1 | 1 | 1,284 | 1,110 | 949 | 694 |
| `drivers` | 1,171 | 0 | 0 | 0 | 1,171 | 704 | 506 | 413 |
| `kernel/bpf` | 2,901 | 10 | 10 | 10 | 2,891 | 2,559 | 2,181 | 1,432 |
| `ipc` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `net` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `crypto` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Other | 9,949 | 290 | 268 | 217 | 9,732 | 6,774 | 5,238 | 3,762 |
| **Total** | **22,069** | **334** | **300** | **249** | **21,820** | **17,086** | **14,278** | **9,965** |

## Nonempty linked families

Each name is an `assembly.linked.by_instruction` key. The 4,313 `barrier`
receipts are zero-length cuts and appear only in the overall closed count.

| Family | Sequential effect | Sites |
| --- | --- | ---: |
| `mov` | Segment-relative load | 2,388 |
| `dec` | Segment-relative decrement | 1,311 |
| `call` | Push return address and transfer to a named entry | 1,268 |
| `inc` | Segment-relative increment | 1,005 |
| `tzcnt` | Count trailing zeros | 544 |
| `lock_cmpxchg` | Compare, conditional store and accumulator result | 523 |
| `lock_xadd` | Add and return the old value | 455 |
| `bt` | Bit-string read and carry | 417 |
| `lock_dec` | Locked decrement | 318 |
| `lock_or` | Locked byte OR mask | 310 |
| `lock_inc` | Locked increment | 244 |
| `lock_add_stack` | Locked add of zero at RSP minus four, including flags | 243 |
| `bsr` | Reverse bit scan | 201 |
| `lock_and` | Locked byte AND mask | 201 |
| `xchg` | Implicitly locked memory exchange | 169 |
| `lock_bts` | Locked bit test and set | 117 |
| `lock_add` | Locked register or immediate addition | 100 |
| `lock_sub` | Locked register or immediate subtraction | 71 |
| `lock_btr` | Locked bit test and reset | 38 |
| `store` | Register to segment-relative memory | 22 |
| `lea` | RIP-relative address calculation | 14 |
| `bsf` | Forward bit scan | 6 |
| **Nonempty** | | **9,965** |

[LinkedInline](../../solver/Solver/EndToEnd/LinkedInline.lean) checks file
slices, enclosing function symbols and operand contracts. Repeated families
require matching cardinality and a proof for every source key at every
proposed PC in the group. A PC establishes neither SSA provenance nor path
reachability. [Empty barriers](../../solver/Solver/EndToEnd/AsmReadOnly.lean)
preserve hardware state at every zero-length cut in the function.

For a near call, the decoded signed displacement must lead from the next
RIP to the exact canonical function symbol. The step decrements RSP by eight
and stores the return address there. Callee execution and return remain open.
The arithmetic and exchange proofs use the incoming address and source
values. [LockedAtomic](../../solver/Solver/Isa/LockedAtomic.lean) separately
relates the store to an interleaved word-level execution given agreement on
the accessed cell. Mixed-width overlap, translation, faults and whole-program
concurrency remain separate obligations.

## Local certificates and residual responsibilities

The regenerated instruction mapping leaves 316 local obligations. The
[scalar checks](../../solver/Solver/Isa/ScalarTemplate.lean) retain the earlier
16 refinements (six shifts, six carry chains, three comparisons and one mask)
and prove 51 more. These local proofs add no linked addresses.

| Additional local effect | Sites |
| --- | ---: |
| 16-bit code with 32-bit addressing, segment-relative reads / writes | 14 / 2 |
| Save the visible DS, FS or GS selector | 7 |
| Immediate BTS / PAUSE in 16-bit code | 3 / 1 |
| Power-of-two alignment with canonical NOP padding | 14 |
| Both MOV and XCHG alternatives, checked separately | 5 |
| Empty tied register or memory operand | 2 |
| Register move / RIP, RSP and RBP capture | 1 / 1 |
| REP MOVSB with restart and count exhaustion | 1 |
| **Additional local certificates** | **51** |

The 16-bit projection assumes permitted linear accesses, loaded segment
bases and visible selectors. It does not load selectors or prove descriptor
permissions. The padding proof covers every starting offset using one-byte
NOPs. Patch selection and actual emitted padding remain unbound. A tied
empty template preserves an input already in its allocated register or
memory location. It cannot create a missing store.

**249 sites remain, with zero unclassified.** Each site has one primary
responsibility. Exception records take precedence over the operation they
protect. The separate primary debt totals are 122 ISA contracts, 98 control
flow, 11 device, 10 privilege and 8 interrupt obligations.

| Responsibility | Remaining effect | Sites |
| --- | --- | ---: |
| `exception-fixup` | Fault paths for 31 repeated copies or fills, 17 selector loads, 19 floating-point or extended-state operations, 9 encoded operations, 9 indirect calls and 3 atomic retry loops | 88 |
| `segment-descriptor` | Segment access, descriptor checks and task or table registers | 34 |
| `cache-tlb` | Cache maintenance, prefetch, invalidation and non-temporal stores | 26 |
| `string-transfer` | Patched clears, copy tails and 16-bit string operations | 20 |
| `stack-switch` | Stack replacement, call and restoration | 20 |
| `control-msr` | CPUID, control register, MSR and XSETBV effects | 18 |
| `fp-vector-state` | Floating-point and extended register state | 11 |
| `io-port` | Scalar and repeated port I/O | 11 |
| `interrupt-flags` | Interrupt frames, mask, wait and breakpoint handling | 8 |
| `power-wait` | Monitor and wait instructions | 6 |
| `indirect-transfer` | Far indirect call and jump | 2 |
| `integer-arithmetic` | Multiply and divide | 2 |
| `call-branch` | Patched call and conditional loop | 2 |
| `crypto-instruction` | Byte-encoded operation | 1 |
| **Total** | | **249** |

## Replay

The checked executable is Linux 7.4.0+ at
`f69035c81d74357401522b7e4275fa6d7f482a85`, with ELF build ID
`39a2a2f68e739a9383b51b1dff7abaebd4005e44`. Use the existing minimal
build with its `source` link and compilation database, the built solver
dependencies and LLVM 19 on PATH. Set `BUILD` to the build directory
and `OUT` to the directory containing the matching `extract.json` and `sites.jsonl`. The following commands
regenerate the local mapping and run the full linked check with Lean 4.35.0.

```sh
export LAKE_JOBS=1 LEAN_NUM_THREADS=1
VMLINUX="$BUILD/vmlinux"
lake build Solver.EndToEnd.LinkedInline Solver.Isa.LockedAtomic Solver.Isa.ScalarTemplate
python3 solver/isa/discharge.py "$OUT/sites.jsonl" --json "$OUT/asm.json" --mapping "$OUT/asm-index.jsonl" --lean-dir "$OUT"
python3 usecases/linux/scripts/linked_sites.py "$VMLINUX" "$OUT"
```

Lean subprocesses ran with `-j1 -M6144 -DwarningAsError=true`.
The replay uses 29 Lean files with 1,525 linked theorem batches.
`inline-summary.json` contains the tiers, scopes and family counts.
`inline-linked.jsonl` records each symbol, PC, byte sequence, binding and
theorem. `inline-residual.jsonl` gives the source key and responsibility for
each remaining obligation.

## Earlier Flow sample

This independent sample covered 41 translation units and 1,357 functions.
Its graph counts are historical and do not enter the inline assembly totals.

| Scope | TUs | Extracted | Flow graphs | Auto Lean Certified | Open (Solver Gaps) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `kernel/seccomp.c` | 1 | 8 | 1 | 1 | 0 |
| `kernel/futex/core.c` | 1 | 34 | 13 | 9 | 4 |
| `mm/slub.c` | 1 | 163 | 26 | 19 | 7 |
| `fs/proc` | 25 | 342 | 71 | 36 | 35 |
| `kernel/sched` | 4 | 672 | 150 | 104 | 46 |
| `kernel/locking` | 9 | 138 | 40 | 29 | 11 |
| **Total** | **41** | **1,357** | **301** | **198** | **103** |
