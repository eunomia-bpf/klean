# Linux 7.4 subsystem verification

The Lean kernel checked **15,174 / 22,069** canonical sequential effects
(**68.76%**) across the unmodified x86-64 minimal build. The inventory
covers **5,457** source-qualified functions. **10,861** linked sites have
nonempty bytes at distinct PCs. The 896 additions preserve every earlier
source key, function, PC, width, family and byte sequence.

The Current column records the project-wide reference at #1705.
The last column gives the results of this replay.

| Measure | #1266 | #1430 | Current | This replay |
| --- | ---: | ---: | ---: | ---: |
| Extracted | 22,069 | 22,069 | 22,069 | 22,069 |
| LocallyCertified | 21,735 | 21,769 | 21,820 | 21,851 |
| PrivAsmTCB | 334 | 300 | 249 | 218 |
| ConditionallyMachineVerified | 15,818 | 15,818 | 17,086 | 17,722 |
| ClosedForProperty | 10,732 | 12,427 | 14,278 | 15,174 |
| Nonempty linked | 6,419 | 8,114 | 9,965 | 10,861 |
| Empty linked barriers | 4,313 | 4,313 | 4,313 | 4,313 |

PR #1430 superseded the 334 remaining and 10,732 closed sites of #1266
with 300 remaining and 12,427 closed. PR #1705 brought those figures to
249 remaining and 14,278 closed. The present replay leaves **218** and
closes **15,174**. Local certificates and residuals partition the full
inventory, **21,851 + 218 = 22,069**.

The property is **the canonical sequential effect at instruction entry**.
The machine tier comprises 15,818 direct proofs, 1,268 linked calls,
403 invalid-opcode traps and 233 pause steps. Of the 6,895 sites outside
the closed tier, 2,548 have a machine proof, 4,129 have only a local
certificate and 218 retain a local obligation. The inventory includes
sites after the first `callbr`. Standalone assembly, LLVM atomic opcodes
and Flow graphs have separate counts.

## Subsystem inventory

The four debt columns track `PrivAsmTCB`. Each row's local certificates
plus final debt equal its extracted count.

| Source prefix | Extracted | #1266 debt | #1430 debt | #1705 debt | Final debt | Local | Machine | Closed | Nonempty |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `mm` | 2,947 | 14 | 14 | 14 | 9 | 2,938 | 2,590 | 2,293 | 1,717 |
| `fs` | 3,255 | 18 | 6 | 6 | 0 | 3,255 | 3,037 | 2,846 | 1,821 |
| `kernel/locking` | 561 | 1 | 1 | 1 | 1 | 560 | 542 | 518 | 379 |
| `kernel/sched` | 1,285 | 1 | 1 | 1 | 0 | 1,285 | 1,143 | 1,014 | 759 |
| `drivers` | 1,171 | 0 | 0 | 0 | 0 | 1,171 | 787 | 640 | 547 |
| `kernel/bpf` | 2,901 | 10 | 10 | 10 | 10 | 2,891 | 2,577 | 2,251 | 1,502 |
| `ipc` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `net` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `crypto` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Other | 9,949 | 290 | 268 | 217 | 198 | 9,751 | 7,046 | 5,612 | 4,136 |
| **Total** | **22,069** | **334** | **300** | **249** | **218** | **21,851** | **17,722** | **15,174** | **10,861** |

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
| `ud2` | Invalid opcode, stopped at the faulting RIP | 403 |
| `pause` | Spin hint, advance RIP by two | 233 |
| `bts_reg` | Signed bit offset, set and return old bit in carry | 98 |
| `lock_bts_reg` | Locked register-indexed bit set | 84 |
| `btr_reg` | Signed bit offset, reset and return old bit in carry | 42 |
| `lock_btr_reg` | Locked register-indexed bit reset | 36 |
| **Nonempty** | | **10,861** |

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

Register-indexed BTS and BTR use the signed byte displacement and the
low three index bits. On a canonical byte address they update that byte,
set carry from its old value and advance RIP. A noncanonical address stops
before changing memory or flags. LOCK is checked in the byte stream.
UD2 stops at its own RIP with the ISA's invalid-opcode result. Delivery to
a handler, page permissions and recovery are outside these linked claims.

## Local certificates and residual responsibilities

The instruction mapping leaves 316 obligations before
[scalar checks](../../solver/Solver/Isa/ScalarTemplate.lean).
The earlier 16 refinements cover six shifts, six carry chains, three
comparisons and one mask. The following 82 local certificates include
the 51 from #1705 and 31 new faultable byte strings. None adds a linked PC.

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
| REP MOVSB with exception fixup and replacement call | 21 |
| REP STOSB with exception fixup and replacement call | 10 |
| **Additional local certificates** | **82** |

The 16-bit projection assumes permitted linear accesses, loaded segment
bases and visible selectors. It does not load selectors or prove descriptor
permissions. The padding proof covers every starting offset using one-byte
NOPs. Patch selection and actual emitted padding remain unbound. A tied
empty template preserves an input already in its allocated register or
memory location. It cannot create a missing store.

For faultable strings the parser checks the original opcode, the three
NOPs implied by the patch lengths, the replacement call, both exception
labels and the type-3 entry. Given precise access decisions, MOVSB needs
a readable source and writable destination, STOSB only a writable
destination. A successful byte restarts at the same PC with RCX decremented.
Zero count skips all accesses and retires through the padding. A fault
redirects the saved PC past the five-byte site with the completed prefix,
remaining count and registers intact. The alternative proof checks the
call transfer and stack write for a canonical target. Patch installation,
symbol relocation, callee execution, permission decisions and exception
delivery remain external.

**218 sites remain, with zero unclassified.** Each site has one primary
responsibility. Exception records take precedence over the operation they
protect. The separate primary debt totals are 122 ISA contracts, 67 control
flow, 11 device, 10 privilege and 8 interrupt obligations.

| Responsibility | Remaining effect | Sites |
| --- | --- | ---: |
| `exception-fixup` | Fault paths for 17 selector loads, 19 floating-point or extended-state operations, 9 encoded operations, 9 indirect calls and 3 atomic retry loops | 57 |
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
| **Total** | | **218** |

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
lake build Solver.Isa.LockedAtomic Solver.Isa.ScalarTemplate Solver.EndToEnd.LinkedInline
lake build Solver.EndToEnd.AsmReadOnly
python3 solver/isa/discharge.py "$OUT/sites.jsonl" --json "$OUT/asm.json" --mapping "$OUT/asm-index.jsonl" --lean-dir "$OUT"
python3 usecases/linux/scripts/linked_sites.py "$VMLINUX" "$OUT" --ledgers "$OUT/portable"
cmp "$OUT/portable/inline-linked.jsonl" usecases/linux/inline-linked.jsonl
cmp "$OUT/portable/inline-residual.jsonl" usecases/linux/inline-residual.jsonl
VMLINUX="$VMLINUX" python3 tests/binary/test_linked_inline.py
python3 tests/extractor/test_linked_sites.py
```

The 31 linked proof files contain 1,659 theorem batches checked with
`-j1 -M6144 -DwarningAsError=true`. The detailed receipts and
`inline-summary.json` stay in `OUT`. Both portable ledgers use paths
relative to the kernel source directory.

* [Linked sites](inline-linked.jsonl) contains 15,174 JSON arrays in
  replay order. Columns are source, function, block, index, hexadecimal
  PC, hexadecimal bytes, family, operand width in bits (zero for no
  explicit data operand), proof file, binding and theorem. An empty byte
  string denotes a barrier.
* [Residual sites](inline-residual.jsonl) contains 218 objects with
  source, function, block, index, decoded assembly text, responsibility
  and primary debt. The first four fields form the same site key in
  both ledgers.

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
