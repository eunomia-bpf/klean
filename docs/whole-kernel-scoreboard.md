# Whole-kernel scoreboard

## Property-relative coverage

Measured 2026-12-31 with Clang 19.1.7 and Lean 4.35.0. Each column counts
evidence for the property and unit in that row. Zero means no proof at
that tier was produced. Function, instruction site and transaction counts
have different units and must be read separately.

| Property and unit | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Minimal build, [preemption balance](../tests/extractor/preempt.toml), functions | 16,979 | 645 | 0 | 0 |
| Minimal build, canonical sequential instruction effects, inline assembly sites | 22,069 | 15,813 | 0 | 0 |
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
Of 3,455 locked x86 templates, 3,453 have sequential instruction
proofs and two `cmpxchg16b` sites use the system interface. Concurrent
atomicity and ordering remain open.

| Assembly result | Through first `callbr` | Full stream |
| --- | ---: | ---: |
| Empty memory clobber | 4,194 | 4,427 |
| Empty register constraint | 70 | 75 |
| Sequential x86lean | 13,618 | 14,546 |
| System interface | 1,061 | 1,192 |
| LNSym | 0 | 0 |
| PrivAsmTCB | 1,493 | 1,829 |
| Total | 20,436 | 22,069 |

The assembly command counts 20,240 sites outside `PrivAsmTCB`. Its
coverage field includes 4,427 empty memory clobbers recognized by syntax.
For the stricter **LocallyCertified** column, the sweep requires each
site's canonical instruction references to resolve to audited theorems.
That leaves 15,813 sites backed by 124 distinct certificates. A compiler
clobber alone gives no DMA ordering proof. Of 5,457 functions with sites,
4,662 have no residual site in the assembly command's classification.

The sweep reads the solver's debt assignment for each residual site.
The first five rows partition all 1,829 residuals. The last row overlaps
every category because canonical replay leaves final binary binding open.

| Debt | Sites | Next obligation |
| --- | ---: | --- |
| ControlFlowLiftingDebt | 394 | Branching assembly and alternatives |
| IsaContractDebt | 1,025 | Operand constraints, decoding and remaining instruction effects |
| MissingInterruptSemantics | 2 | Interrupt acceptance and restore |
| MissingPrivilegeSemantics | 65 | Privileged register effects |
| MissingDeviceSemantics | 343 | Port I/O transitions |
| MissingBinaryBinding | 22,069 | Link final instruction bytes, operands and relocations |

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
successors, resolves each inlined location against its own debug file,
and checks lock pointer and saved flag pairing. Returning paths through
the compiled helpers supply flag save, CLI, locked compare-exchange,
unlock and conditional STI evidence. The replay treats nested masks
independently of software preemption. It checks the width, offset and
value of both doorbells, interrupt masking and the reset command.

The [transaction execution](../solver/Solver/Certificate/Execution.lean)
emits Core labels for CPU and handler memory effects, release, posted
MMIO, autonomous descriptor fetch and completion write, IRQ raise,
delivery and reset acknowledgement. A second notification of the same
producer index adds no request. A mask write may leave an interrupt pending.
Detachment prevents later delivery. Device progress can occur between CPU
steps, even during a masked interval. The search fails on exhaustion.

Lean checks three executions from the same pack and separate LLVM modules.

| Source | Machine result |
| --- | --- |
| Unmodified | All reachable fetches observe publication. A trace completes the handler and reclaims the region. No CPU, handler or DMA access overlaps the freed region. |
| Delete `dma_wmb()` | Replay fails. A reachable DMA read can fetch the descriptor before visibility. This violates publication ordering. |
| Delete the shutdown reset | Replay fails. A reachable DMA write overlaps the reclaimed region, directly refuting `noAccessAfterFree`. |

The two mutations are scratch copies. Neither is an upstream finding.

### Scope of the proof

For the projected instruction stream, `implementation` proves the precise
`ContractSatisfied` obligation and `device_spec` checks the response relation.
`possible_reachable` lifts successful witness searches to Core traces.
`delivery_eligible` checks the single routed vector against interrupt
eligibility and CPU masking. `descriptor_byte` realizes visible and pending
bytes in the device memory semantics under clean initial queues. This
existence theorem leaves the full multi-byte memory refinement open.

For a concrete driver machine, `driver_no_access_after_free` composes CPU
and DMA invariants over the same reachable states. Its residual list
requires software refinement and a separate `deviceSpec`. The indexed
closure theorem `checkClosure_discharge` removes one software slot only
with a proof for the exact machine, initial state and contract. Every
other active premise remains, even when names coincide.

The slice tracks one coherent region, one request, one foreground CPU
and a non-nesting handler. Physical addresses and IOVAs are symbolic.
The program projection, path feasibility, access completeness, allocation
and translation binding, interrupt routing and flag restoration, device
ordering, reset drain and correspondence to linked bytes remain external.
The theorem does not establish closure for the Linux binary.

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

The sweep checks function identities, cold and warm graph hashes, proof
counts, ordered site hashes and per-instruction receipts before writing
`summary.json`. Read `tiers` for functions and `assembly.tiers` for sites.
The transaction writes `paths.json` only after the Lean audit succeeds.
It records its own tiers, helper and driver CFG walks and digests for
inputs, generated LLVM modules and the temporary proof.
