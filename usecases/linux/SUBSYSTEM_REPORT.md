# Linux 7.4 Subsystem Verification Baseline (Generic Solver Only)

Per [DECISIONS.md](../../DECISIONS.md), this report measures **only** the zero-handwriting generic automatic pipeline (`extractor/llvm/extract.py` -> `solver/flow/solve.py` -> Lean kernel `checkInv`/`FlowScan`). Hand-copied CFG projections and manual per-function Lean proofs are prohibited and have been removed.

## Baseline Measurement

- Linux 7.4.0+ (`f69035c81d74357401522b7e4275fa6d7f482a85`), x86-64 Clang 19.1.7, Lean 4.35.0.
- 41 translation units across 6 core subsystems (`kernel/seccomp.c`, `kernel/futex/core.c`, `mm/slub.c`, `fs/proc`, `kernel/sched`, `kernel/locking`):
  - **1,357** extracted functions, **0** unknown IR operations.
  - **301** Flow graphs selected -> **198 / 301** automatically certified and replayed by Lean with **zero hand-written proofs**.

| Scope | TUs | Extracted | Flow graphs | Auto Lean Certified | Open (Solver Gaps) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `kernel/seccomp.c` | 1 | 8 | 1 | 1 | 0 |
| `kernel/futex/core.c` | 1 | 34 | 13 | 9 | 4 |
| `mm/slub.c` | 1 | 163 | 26 | 19 | 7 |
| `fs/proc` | 25 | 342 | 71 | 36 | 35 |
| `kernel/sched` | 4 | 672 | 150 | 104 | 46 |
| `kernel/locking` | 9 | 138 | 40 | 29 | 11 |
| **Total** | **41** | **1,357** | **301** | **198** | **103** |

## Generic Solver Gaps Driving Remaining 103 Graphs

Rather than hand-writing per-function Lean files, closing the remaining 103 graphs requires three general upgrades in `solver/`:

1. **Path-sensitive conditional edge transfer**: automatic branch polarity handling for `trylock`, `IS_ERR`, and non-null pointer return checks.
2. **Interprocedural bottom-up helper summary inference**: automatically deriving callee `(pre_held, post_delta, may_sleep, cond_effects)` from IR rather than manual helper tables.
3. **Multi-resource vector state in `Solver/Flow.lean`**: native simultaneous tracking of independent locks, IRQ state, RCU depth, and refcounts declared in `.toml` packs.

## Inline assembly coverage

The Linux 7.4 x86-64 minimal build has **22,069** extracted inline sites
in 5,457 functions. The property is the canonical sequential effect at a
linked cutpoint. The comparison uses the 5,886-site baseline at `21272624`.
Each row counts source occurrences, including those after a `callbr`.
Standalone assembly, LLVM atomic opcodes and Flow graphs have separate counts.

The linked replay passed 253 kernel batches. Regenerating the local mapping
on the same extraction certifies five more DIV alternatives than the cached
mapping, reducing local PrivAsmTCB from 339 to 334. Both mappings select the
same 15,818 direct proofs and the same 10,732 linked receipts. All local
counts below use the regenerated mapping for this revision.

> Superseded baseline: the 334 remaining `PrivAsmTCB` sites and 10,732
> closed (48.63%) in this report are superseded by `512e2b74` (PR #1430)
> as recorded in [`docs/whole-kernel-scoreboard.md`](../../docs/whole-kernel-scoreboard.md):
> 21,769 locally certified plus 300 remaining `PrivAsmTCB` sites
> (21,769 + 300 = 22,069), with 12,427 closed (56.31%). The totals below
> are kept for the historical `db1629b2` (PR #1266) measurement only.

| Linked effect | Before | After |
| --- | ---: | ---: |
| Segment reads | 2,388 | 2,388 |
| Register scans, BT and LEA | 1,182 | 1,182 |
| Segment INC and DEC | 2,316 | 2,316 |
| Empty compiler memory barriers | 0 | 4,313 |
| LOCK OR and AND byte updates | 0 | 511 |
| Register to segment MOV stores | 0 | 22 |
| **ClosedForProperty** | **5,886 (26.67%)** | **10,732 (48.63%)** |

The 3,570 read-only results include 544 TZCNT, 201 BSR, 6 BSF, 417 BT
and 14 LEA sites alongside the segment reads. Segment counters split into
1,005 INC and 1,311 DEC. There are 6,419 nonempty instruction addresses.
The other 4,313 occurrences share 1,641 function symbols.

| Source prefix | Extracted | Local PrivAsmTCB | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| `mm` | 2,947 | 14 | 2,267 | 1,522 |
| `fs` | 3,255 | 18 | 2,600 | 1,896 |
| `kernel/locking` | 561 | 1 | 456 | 293 |
| `kernel/sched` | 1,285 | 1 | 1,046 | 790 |
| `drivers` | 1,171 | 0 | 698 | 371 |
| `kernel/bpf` | 2,901 | 10 | 2,302 | 1,622 |
| `ipc`, `net`, `crypto` (no compiled C input) | 0 | 0 | 0 | 0 |
| Other | 9,949 | 290 | 6,449 | 4,238 |
| **Total** | **22,069** | **334** | **15,818** | **10,732** |

### What a linked receipt proves

[LinkedBarrier](../../solver/Solver/EndToEnd/AsmReadOnly.lean) checks a
side-effecting, void, clobbers-only template and its executable ELF function.
An empty encoding cannot identify a source PC. The proof covers **every**
zero-length cut in that function, including the end. The receipt uses entry
as a representative. Zero hardware steps preserve the entire state, including
RAM, registers, devices and interrupt shadow. The SSA call passes the blank
template check and emits a compiler ordering marker. It requires no CPU
buffer drain. The proof does not reconstruct compiler scheduling or show
where a particular barrier occurred in an optimized execution.

[LinkedMask and LinkedInline](../../solver/Solver/EndToEnd/LinkedInline.lean)
check actual file-backed bytes, operand widths and addressing. A mask update
requires an F0 prefix, a tied byte memory operand, and the low byte of the
declared immediate. The decoded base, index, scale and displacement determine
the address. The instruction changes only that byte in virtual memory and
computes flags and next RIP. Given the translation of that byte, agreement
with RAM and a drained issuing CPU, the same physical update is one
`Memory.Step.rmw` under either the locked or sequentially consistent label.
Every other physical byte is unchanged. Conversely, `locked_order` proves
that a physical LOCK byte step requires an empty issuer buffer and can be
replaced by MFENCE, a sequentially consistent RMW and MFENCE with identical
endpoints. This is a local ordering result. Whole-program atomicity under
interference still requires a translation and coherence invariant. The MOV
case checks a named eight-byte object and a register source. It makes no
atomicity claim.

Source identity, compiler allocation, entry reachability, fault handling and
runtime patch selection remain outside this property. Repeated nonempty
families require matching multiplicities and distinct addresses. Each
instruction proof covers every key in its group.

### Open semantic inventory

**11,337** sites remain open for the linked property. The following four
groups are disjoint. The first three already have local certificates, giving
21,735 locally certified sites including the closed ones.

**1. Direct effects awaiting linked binding (5,086).** These need matching
functions, executable ranges and, where applicable, exact operands and bytes.

| Responsibility | Open |
| --- | ---: |
| Empty compiler barrier, missing unique definition, symbol or executable extent | 114 |
| Explicit LOCK updates, detailed below | 2,942 |
| Memory XCHG with implicit locking | 186 |
| Segment loads / other loads | 395 / 70 |
| Segment stores / other stores | 201 / 71 |
| Segment / other non-LOCK arithmetic and exchange updates | 444 / 113 |
| Non-LOCK bit set, clear or complement | 348 |
| BT and TEST flag reads | 23 |
| Scans, address computation and NOP | 179 |

The 3,453 direct LOCK sites break down as follows. Width suffixes use AT&T
notation. The two additional CMPXCHG16B templates belong to the system
interface below. The 245 stack ADD-zero fences are included in ADDL.

| Opcode | Direct | Linked |
| --- | ---: | ---: |
| ORB / ANDB | 550 / 208 | 310 / 201 |
| ORL / ORQ / ANDQ / XORB | 2 / 6 / 9 / 25 | 0 |
| INCL / INCQ / DECL / DECQ | 184 / 107 / 306 / 65 | 0 |
| ADDL / ADDQ / SUBL / SUBQ | 282 / 99 / 34 / 47 | 0 |
| BTSL / BTSQ / BTRQ | 2 / 292 / 119 | 0 |
| XADDL / XADDQ | 444 / 90 | 0 |
| CMPXCHGL / CMPXCHGQ | 319 / 263 | 0 |

**2. Local template or operand certificates (3,414).** These need a complete
path or operand binding before a machine receipt can cover the occurrence.

| Responsibility | Sites |
| --- | ---: |
| Call and continuation / optional call in patched code | 1,469 / 162 |
| `callbr` target selection and successors / UD2 trap delivery | 563 / 504 |
| PAUSE progress / MFENCE / SFENCE / optional LFENCE | 247 / 13 / 4 / 25 |
| Runtime immediates / alternative MOV / alternative DIV | 98 / 62 / 5 |
| Comparison and arithmetic sequences / register zeroing / wide MUL or DIV | 116 / 12 / 21 |
| Symbol relocation for LEA | 9 |
| Repeated stores / single-element string moves | 25 / 4 |
| Empty tied register / empty input with memory clobber | 43 / 32 |

**3. System interfaces (2,503).** Each needs a platform transition or
response, any fault and exception path, and linked code binding.

| Responsibility | Sites |
| --- | ---: |
| IRQ mask CLI / STI shadow / STI plus HLT / saved flags / HLT | 299 / 373 / 1 / 274 / 7 |
| RDMSR / WRMSR / MSR status and fixup | 191 / 275 / 65 |
| Control registers / debug reads / debug writes | 52 / 10 / 31 |
| Port I/O / system calls | 338 / 5 |
| CPUID / timestamps / performance counters / other platform registers | 125 / 62 / 5 / 36 |
| STAC / CLAC patch selection and access control / faultable moves | 74 / 101 / 100 |
| RDPKRU / WRPKRU / SWAPGS | 18 / 7 / 4 |
| LIDT / LGDT / SIDT / SGDT | 10 / 7 / 1 / 5 |
| INVLPG / INVLPGB / TLBSYNC | 6 / 7 / 12 |
| CMPXCHG16B comparison, paired results and atomicity | 2 |

**4. Local PrivAsmTCB (334).** The primary debt tags are ISA contract
(202), control flow (103), privilege (10), device (11) and interrupt (8).
The same 334 sites below are grouped by the effect that still needs proof.
Mixed templates count once. The 16-bit target takes precedence.

| Responsibility | Sites |
| --- | ---: |
| 16-bit boot execution, including segment access, system instructions, I/O and transfers | 66 |
| String copy, clear and compare, including alternatives and faults | 51 |
| Selector, descriptor and task register effects | 32 |
| Floating-point and extended state, including save and restore | 30 |
| Cache maintenance, prefetch and VERW effects | 29 |
| Stack switch and call / indirect call / alternative call / branch | 20 / 9 / 1 / 1 |
| Faultable exchanges and RMW sequences / patched MOV versus XCHG | 10 / 5 |
| Alignment / runtime-patched constants | 14 / 7 |
| Byte-encoded operations and associated fault paths | 12 |
| Exception-table loads / non-temporal stores | 11 / 3 |
| Arithmetic, carry chains and register capture | 9 |
| Interrupt frames, STI with wait, breakpoint and far jump | 8 |
| Port and repeated string I/O | 8 |
| Monitor, wait and translation invalidation | 6 |
| Empty memory-capable tied operands | 2 |

To reproduce, generate the inline site stream and local mapping with the
[whole-build commands](../../docs/whole-kernel-scoreboard.md#reproduce), then
run `python3 usecases/linux/scripts/linked_sites.py "$BUILD/vmlinux" "$OUT"`.
Read `assembly.linked.by_instruction` and `assembly.tiers` in
`inline-summary.json`. Join `sites.jsonl` and `asm-index.jsonl` by source,
function, block and index. Remove the occurrences in `inline-linked.jsonl`
before grouping open records by machine receipt, template, platform and
primary debt. A memory clobber on an instruction adds no separate site.
