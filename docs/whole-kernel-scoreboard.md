# Whole-kernel scoreboard

## Property-relative coverage

Measured 2026-12-31 with Clang 19.1.7 and Lean 4.35.0. Each column counts
evidence for the property and unit in that row. Zero means no proof at
that tier was produced. The two populations are disjoint.

| Property and unit | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Minimal build, [preemption balance](../tests/extractor/preempt.toml), functions | 16,979 | 645 | 0 | 0 |
| [PVSCSI](../usecases/linux/packs/pvscsi.toml), one projected transaction, no access after free | 1 | 1 | 1 | 0 |

- **Extracted** counts parsed LLVM functions for the compilation database,
  or the separately compiled slice with selected CFG walks.
- **LocallyCertified** requires successful reflective replay and axiom audit.
  The sweep checks a binary discipline for preemption increments and
  decrements. Of 860 active functions, 645 passed, 102 released an unheld
  resource, 40 had conflicting states, 33 had conflicting exits and 40
  hit a forbidden held state in this projection. The other 16,119 functions
  are inactive. Neither participation nor a resolved call edge counts as a proof.
- **ConditionallyMachineVerified** requires a theorem on reachable states
  of one machine, with residual assumptions in its premises.
- **ClosedForProperty** requires transitive implementation, hardware and
  artifact obligations to be settled for the named property.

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

**22,069 inline assembly sites** is the denominator throughout. Counting
only through each function's first multiline `callbr` reproduces the older
20,436. The other 1,633 sites occur later in those same functions.
Standalone assembly files are outside this count.

**Atomic ops = 0** counts the LLVM opcodes `atomicrmw`, `cmpxchg` and `fence`.
The metric excludes atomic loads and stores and inline instructions.
The extractor recognized 3,455 locked x86 templates. Of these, 3,453
have canonical sequential checks and two `cmpxchg16b` sites remain open.
None of these counts establishes concurrent ordering.

| Assembly result | Sites |
| --- | ---: |
| Empty memory clobber | 4,427 |
| Sequential x86lean | 11,387 |
| LNSym | 0 |
| PrivAsmTCB | 6,255 |

The [site comparison](../usecases/linux/SUBSYSTEM_REPORT.md#inline-assembly-coverage)
gained 22 RIP-relative LEA sites over the earlier 11,365 sequential x86
checks. There are 88 canonical certificates and 2,976 of 5,457 functions
with sites have no residual site. A clobber alone proves no DMA ordering.

The sweep assigns one primary category to each residual site using
the lowering reason, then instruction text. Categories are disjoint for
accounting. All 22,069 sites still require binding to the final binary.

| Primary debt | Sites | Next obligation |
| --- | ---: | --- |
| ControlFlowLiftingDebt | 2,675 | Calls, branching assembly and alternatives |
| IsaContractDebt | 1,498 | Operand constraints, fences and remaining instruction effects |
| MissingInterruptSemantics | 953 | Interrupt flags, mask and restore |
| MissingPrivilegeSemantics | 646 | Control registers, MSRs and privileged effects |
| MissingDeviceSemantics | 340 | Port I/O transitions |
| MissingBinaryBinding | 143 | Unsupported target or unresolved empty template |

## P5 transaction and trust boundary

PCI is disabled in the minimal build. This extra translation unit uses
the existing generated headers and flags from `drivers/base/core.c` with
`-DCONFIG_PCI=1`, debug information and declaration emission. The driver
is outside the linked kernel. Its unmodified source has SHA-256
`5a9133fcebfadedcc61679532d9956c685d226ef1a342d24cbd45c6f68c5f722`.

The replay follows a successful non-read/write submission through the
queue, a handler unmapping the buffers, recording success, calling
`scsi_done` and advancing the consumer index, and removal
through shutdown and coherent ring-state reclamation. It follows LLVM
successors, selects effects using inline debug locations and checks
lock pointer and saved flag pairing. The compiled lock helpers supply
evidence for flag save, CLI, locked compare-exchange, unlock and STI.
Mask nesting is independent of software preemption.

The projection explores foreground execution interleaved with a posted
doorbell, autonomous DMA fetch and completion write, interrupt raise,
delivery and a non-nesting handler. Removal detaches the handler and
waits for reset acknowledgement. Exhausting the search budget fails
verification. A separate witness reaches reclamation after consumption.

`driver_no_access_after_free` excludes CPU, handler and DMA accesses
overlapping the reclaimed physical region. It composes two invariants
over the same `MachineSemantics`. The software contract binds the
projection, aliasing, reclamation and visible accesses to the path.
`verified_implementation` removes this premise only with an exact
`ContractSatisfied` proof. Device behavior remains a `deviceSpec`
premise. LLVM path feasibility and effect completeness, compiler and
binary correspondence, flag restoration, release ordering, address
translation, reset drain and interrupt routing remain refinement
obligations. The replay covers one coherent allocation and one request.

The script recompiles two scratch copies. Deleting `dma_wmb()` permits
publication before visibility in the projection. Deleting the shutdown
reset permits a DMA access after reclamation. Lean requires both checker
rejections and corresponding witnesses. These injected faults provide
no evidence of an upstream defect.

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
python3 usecases/linux/scripts/driver.py --source-dir "$SOURCE" --build-dir "$BUILD" \
  --work-dir "$WORK/driver"
```

The sweep checks function identities, cold and warm replay totals, ordered
site hashes and debt reconciliation before writing `summary.json`.
The transaction output includes `paths.json` with CFG walks and digests,
the LLVM modules and the temporary Lean replay.
