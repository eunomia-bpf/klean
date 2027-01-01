# Linux Kernel Module Target (`snapshot.c`)

This directory contains a real out-of-tree Linux kernel module C fixture (`snapshot.c`, `Kbuild`) and declarative verification rules (`snapshot.toml`).

Per [DECISIONS.md](../../../DECISIONS.md), hand-written per-module Lean state machines are prohibited. All module verification runs strictly through the generic `extractor/` (`klean-extract`) and `solver/` (`klean-solve`) pipeline over Clang-extracted LLVM IR and declarative rule packs.

The fast contract regression suite uses `safety.toml` with the unlinked
`../ci/safety.c` fixture. It checks raw-lock, RCU and reference balance, forbids
sleep while raw/RCU resources are held, and enforces detach-before-drain-before-
free with explicit teardown entry/exit resources. External primitive contracts
are assumptions. These are resource-kind checks, not pointer-identity checks
or an arbitrary-concurrency proof of teardown UAF freedom. They do not yet
certify the complete `snapshot.c` module.

`livepatch.toml` selects the locked functions, the configuration selector
and the receive handler in that fixture.
`klean-solve equiv old.ll new.ll --pack usecases/linux/module/livepatch.toml`
replays return-or-trap equivalence and both Flow boundary contracts.
An arithmetic-result mutation and a lost unlock must fail. Identical traps
satisfy this relational property; it does not claim absolute UB freedom.

## Descriptor publication during a live update

The optional `[publication]` table selects one callback pair. Use `write`
for a single field or `writes` for a nonempty list of distinct field
patterns. Each pattern names a direct callee followed by its exact LLVM
operands. The report gives the number of checked patterns in
`publication_fields`.

Lean checks a separate block entry table for each field against both
typed bodies. This avoids enumerating combinations of field states.
Every field follows the same mixed path to the same notification.
Each doorbell requires a fresh write to every field since the previous
doorbell and an outbound barrier after each field's last write. One
barrier can cover several fields. A barrier before a write gives that
write no credit. The check covers loop back edges and prefixes of paths
that never return. Normal returns require a completed publication.
The optional protocol pack separately requires acyclic callbacks.

The fixture writes two bytes under the lock. One branch publishes
twice, reversing the field order on the second round. Extended smoke
omits a field or barrier from that round, removes the first common
barrier, rewrites a byte after it, or changes the notification register.
Both versions carry the same defect in each negative check.

For a matching machine execution all fields have their specified values
in RAM and in the DMA view at the doorbell. Each field projection must
match the same trace prefix, CPU, device and register. Interrupts can
nest between effects. The stack check rejects a selected write, barrier
or notification inside a nested handler, even if the handler returns
before the doorbell. Raising a request alone leaves the stack unchanged.
Compiler barriers, CPU fences and register reads cannot publish a byte.

The implementation must bind the calls to physical bytes and prove the
old context's lifecycle and hardware frames, including silent device
effects. For each field a later DMA read retains visibility when its
intervening projection is empty. With access coverage for that generation
the slot is live at notification and fetch. Any later freed state has
no readers or overlapping access. Repeated publication alone gives no
guarantee that the device finished fetching a previous descriptor.
The fixture supplies local certificates only. Device behavior, address
translation, execution binding and binary binding remain open.

## Interrupt return across versions

Run `klean-solve equiv old.ll new.ll --pack usecases/linux/module/interrupt.toml`
on the two extractions of `../ci/safety.c`. The optional `[handoff]` table
applies to every selected pair. Its `profile` is `device`, `x86Tso`, `sc` or
`sequential` (with an explicit `cpu`). The `fences` table binds direct
zero-argument calls to ordering tags. The optional `readback` pattern
matches a direct callee and all operands in order. Unclassified calls
can write to either queue.

Each invocation starts with a potentially dirty queue. The solver proposes
reachable pairs of block labels and queue states. Lean checks each pair
against both typed bodies, including every successor and loop back edge.
The handler can switch versions at each block. Nested handlers can do the
same, even when they interrupt the caller after its final barrier. Each
return must leave the queue drained. The device fixture requires `dmaWmb`.
A CPU fence, a compiler barrier, a path bypassing the barrier or a later
write fails the device check. Termination remains a separate obligation.

The machine theorem pairs delivery and return on the same CPU. Nested
interrupts must balance without popping the interrupted frame. Return
restores the original service stack, preserves pending requests and leaves
no buffered write to the selected byte on this CPU. Other CPUs can still
have active handlers. CPU-only profiles require the inactive device queue
to start clear for this byte.

With `readback`, Lean checks a second table for the shared posted queue.
Both tables start dirty and use the same mixed path. A matching register
read clears only the posted obligation. A fence clears only the applicable
CPU obligation. The fixture reads the status register and publishes the
completion before returning. Extended smoke skips the read on one branch,
changes its operand, or posts a write between the read and the barrier.

The joint theorem requires the old context's lifecycle and hardware proofs
and a binding of both projections to one execution. The bus projection
includes writes from every CPU to the device and all port outputs. A remote
write can precede a matching readback. A later write needs another readback
before return, including inside nested handlers. The implementation must
establish the device and register contract. The checker preserves the
interrupted stack at every suspension and proves queue emptiness at return.
For each subsequently reachable state, the lifecycle projection excludes
CPU, handler and DMA accesses to freed generations. A new posted write can
still occur after return. The command reports local coverage only.

Covering every CPU's writes and fences by completed invocations supplies
the queue check for retirement. These local certificates leave the trace
binding, fence implementations, active users, the old implementation's
lifecycle proof and binary binding open.

## Receiving a DMA byte in an interrupt handler

The optional `[reception]` table in `livepatch.toml` selects a handler pair,
an inbound barrier and a byte load by direct callee and exact operands.
Lean checks one table of block labels and ordering states against both
typed bodies. A barrier can precede a branch or a version change. Each
load consumes its barrier, so every loop iteration must order its own
load. A path may skip both operations. Returning with an unused barrier,
reusing a barrier, or reaching a conflicting operand fails replay.
Both bodies must also have a path from entry to a selected read. This
checks graph reachability only. Branch feasibility remains open.

The conditional theorem follows a coherent DMA write by device and
transaction ID to the physical byte pinned at submission. The byte must
start drained and pass the per-CPU drain check up to completion. The
inbound barrier orders the handler read without draining buffered stores
or publishing outbound writes. No CPU may write the byte before the
load. Intervening DMA completions can read the same byte or write other
bytes. For every matching device and transaction ID, the proof uses the
outstanding transfer immediately before that completion, including
transfers submitted during the wait.

The selected source must have no pending request on this vector at
completion. At delivery it must be the only pending source routed to
this CPU for the vector. Other devices can share the vector on other
CPUs. Delivery then implies a fresh raise by the selected device.
The handler can be interrupted again. Neither
a nested handler nor another CPU can supply its barrier. At the load,
the delivered frame is on top and the byte equals the completed payload.
The lifecycle projection excludes prior free of this generation and
overlapping access after retirement.

These conclusions require the old implementation, hardware projections,
device contract and a matching mixed execution. The device must establish
the relationship between completion and request. A shared source alone
cannot prove that relationship. The fixture certifies local call order
and leaves instruction lowering, physical binding and binary execution open.

## Resolved configuration replay

After building the executables, run from the package root with an existing
pinned Linux tree and its minimal build.

```sh
python3 usecases/linux/scripts/module.py --linux-src "$LINUX_SRC" --build-dir "$BUILD_DIR"
```

The script resolves eight combinations from `../cross_config/snapshot.toml`
using the existing Kconfig executable. It regenerates the configuration and
bounds headers in scratch, retains the other generated headers and compiler
flags, and compiles the unchanged source with `-DMODULE`. Each row reports the
resolved selectors, configuration digest and replay results. The input is
module IR. No kernel image or loadable binary is built or loaded.

`drain.toml` and `callbacks.toml` cover all six definitions. On the pinned
headers each profile yields 21 audited certificates. Initialization transfers
five resources on one success path and unwinds on four failure paths. The
timer, notifier and proc callbacks must drain before the label is freed.
The buffer check assumes a live eight-byte ioctl output and at least one
initialized label byte. It checks both output stores and the counter accesses.
The lock checks assume the declared effects of external primitives and the
blocking helper. They track resource kinds, without proving lock identity,
interrupt flag restoration or the implementations of the removal primitives.

| Resolved profile | Read-side projection | Maximum ioctl blocks |
| --- | --- | ---: |
| SMP without RT | GS-relative counter | 3 |
| UP without RT | Local counter | 3 |
| RT with SMP or UP | RCU calls | 1 |

The script compares the complete reported projections with BPF on and off.
This establishes invariance for this module sample only. The block bounds
assume completion of called primitives. The integer checks cover the extracted
binary operations, with no claim about cast flags or arbitrary pointer aliases.

The optional `transition.toml` in the livepatch manifest also checks the
unlinked fixture's two reader sources, callback bounds and resource effects
in both inputs. The two packs must agree on the Flow rules used by a shared
callback. For neutral Flow contracts,
any sequence of completed old and replacement callback walks restores the
entry resources. Either teardown must close the shared registration and
drain readers from both versions before reclamation. Each reader source
uses the instruction simulation to transfer the shared gate and wait
contract from the old context to the mixed execution.

## Instruction observations across versions

The call proof compares return observations. The instruction proof allows
a CPU to resume at any instruction after a version change, with background
steps between instructions. Both bodies must start at `entry`. Other
blocks may appear in a different order. Replay checks lookup by label.

Each pair reports its `alignment`. For `exact` pairs the typed statements
match. A `commutative` pair can exchange the operands of integer `add`,
`mul`, `and`, `or` and `xor`. Widths, flags, destinations, call arguments
and terminators must still match. Lean evaluates each original instruction
and proves equality of intermediate states, including poison propagation.

The pack uses one `module_observation` for the instruction simulation and
all hardware certificates. It defaults to `exact`. If any pair needs
commutation, the effect handler sees symmetric operands in canonical order
throughout the pack. A handler that depends on their original order is
outside this guarantee. Extended smoke swaps operands inside a locked
callback and then adds a signed overflow flag to test rejection.

The `module_contract` result requires a machine contract and lifecycle
projection for the old execution on the same initial state. Given those
proofs and the residual assumptions, the mixed execution preserves the
contract and excludes CPU, interrupt and DMA accesses to freed generations.
The simulation must preserve covered accesses and agree on allocation
generations and outstanding reader counts.

The fixture reports three extracted and locally certified pairs. Both higher
tiers remain at zero. The real scheduler, saved continuations, effect handler,
shared registration, synchronous drain and binary binding need separate
proofs.

The retirement certificate transfers a conditional theorem to the selected
pairs. The old execution must implement the lifecycle protocol and account
for access by normal code, handlers and devices. Given initially ordered
handler stacks and empty queues for the byte, Lean checks a trace prefix
through reclamation. A buffered store needs a later drain on its own CPU.
A handler can write again after a fence. Device publication requires an
outbound barrier even after a CPU fence or register readback. Silent drains
may go unrecognized. For accepted prefixes the theorem preserves the RAM
and DMA observations separately and excludes overlapping accesses throughout
the suffix. The command supplies neither a concrete trace nor the proof of
the old implementation.

## Interrupts, transfers and posted writes at free

The optional `[equiv.quiescence]` table in `livepatch.toml` supplies three
projections of one execution prefix through free. The fixture uses a
hypothetical trace. The CLI reports it as `quiescence_script`. All three
projections must match that same prefix, including background steps and
interrupted callbacks of either version.

* For `vector`, retain each `["raise", source]`, `["deliver", cpu]` and
  `["resume", cpu]` in order. A resume is the interrupt return on that CPU.
  Two raises from a source known to be pending set one bit. Delivery hides
  the source, so replay forgets which bits are certain and keeps an upper
  bound on their count. This can reject a quiet trace. A second raise during
  service may reach another CPU. Both handlers must return.
* For `device`, record every DMA read and write as `submit` and each
  completion as `complete` in `transfers`. A completion needs an outstanding
  transfer. The implementation must prove transaction identity and the
  physical address pinned at submission.
* In `posted`, keep each MMIO write to that device and every port output
  as `write`. Only a read of `register` on the selected device counts as
  `readback`. The queue may start nonempty. The final operation must be a
  readback. The separate `posted_io` check below projects calls from IR.

Given an initially quiet vector, ordered service stacks, an idle device
and the old implementation's lifecycle and hardware proofs, the vector
is quiet and both queues are empty at free. On every reachable suffix,
the retired generation has no readers, overlapping access or pinned
transaction on that device. Fresh interrupts and unrelated DMA remain
possible. Replay supplies local evidence only. Execution, the projection
bindings, hardware contracts and binary binding remain open.

Both inputs also replay the teardown Flow contract. The fixture requires
removal of the proc entry before timer shutdown. Swapping these calls still
drains both sources before free but violates the resource dependency.
Extended smoke rejects this swap, a changed lock operand that preserves
resource counts, and a change confined to the configuration selector.

## Posted writes at teardown

The optional `[equiv.posted_io]` table in `livepatch.toml` names two direct
calls by symbol and exact LLVM operands. The free site comes from the
protocol pack. For each version Lean checks that the last selected operation
before free is a readback. The initial queue may be nonempty. Extended smoke
removes the readback, changes its register and issues another write after it.

For a machine trace the projection includes writes to the selected device,
reads of the designated register on that device and all port outputs, whose
labels omit the device. Interference can occur before any matched operation.
A handler write after the last readback invalidates the binding even when
the interrupted CPU resumes with an empty service stack.

The conditional theorem requires the old implementation's lifecycle and
queue proofs plus a match between the projected trace and either teardown.
It yields queue emptiness at free and excludes later accesses to that
allocation generation. Device behavior, call lowering and the match through
free remain obligations. A register read alone proves neither descriptor
publication nor completion of outstanding DMA. The unlinked fixture supplies
local certificates only.

## Switching to replacement-only dispatch

The optional `[cutover]` table in `livepatch.toml` describes a hypothetical
execution of the paired functions. List every CPU eligible to dispatch
them in `cpus`. Use `sequential` for a single selected CPU, or choose
`sc`, `x86Tso` or `device`. The inline `events` array uses the physical
region rows below plus `["ack", cpu]` for an external return from the
symbol in `ack`. Retain all those events in order across CPUs.

Lean checks the prefix before each CPU's first acknowledgement. Starting
outside interrupt service, the CPU must have returned from all local
handlers in stack order. Another CPU may still be in a handler. The check
starts with a possible local backlog and tracks stores over the entire
physical address range. A locked update drains the TSO FIFO. Under device
ordering it can itself dirty a byte. An inbound barrier cannot publish
that byte. Later acknowledgements cannot repair an early one.

The conditional theorem requires the projected events to match one
execution, the old implementation's lifecycle and hardware proofs, and
coverage of every dispatch CPU. Inactive device queues must start empty.
The scheduler must set the version bit at a normal-path acknowledgement
with drained queues and preserve it thereafter. Under those premises,
every subsequent mixed trace is also a replacement-only trace with the
same final state and conversely. After any free, CPU, handler and DMA
reader counts for that generation are zero and no overlapping access
is enabled. This leaves the scheduler contract, actual execution, posted
I/O, translation and binary binding open. The fixture supplies local
evidence only.

## Retirement of a physical region

Add `--retirement-pack region.toml` to `klean-solve equiv old.ll new.ll --pack livepatch.toml`
to replay a projected machine trace ending at reclamation. For example,
the following pack selects 64 bytes starting at physical address 4096.

```toml
profile = "device"
base = 4096
size = 64
trace = "events.json"
```

The range must be nonempty and fit in the 64-bit physical address space.
Other profiles are `sc`, `x86Tso` and `sequential`. Only `sequential` takes a
`cpu` integer. Resolve the JSON path relative to the pack. Supply a JSON
array of rows with the exact fields below, in execution order across all
CPUs. Include every event of these kinds, even at unrelated addresses.

| Event | Row |
| --- | --- |
| Store | `["memWrite", cpu, domain, address, 1, value, order]` |
| Atomic update | `["atomicRMW", cpu, address, 1, old, new, order]` |
| Fence | `["fence", cpu, order]` |
| Entry | `["irqDeliver", cpu, vector]` |
| Return | `["irqReturn", cpu, vector]` |

Use the spelling of the Core order tags. A `normal` store takes `none`.
An `atomic` store takes `relaxed`, `release` or `seqCst`. Updates and fences
follow the byte semantics. The checker tracks CPUs with outstanding stores
across the range without enumerating bytes. Each return must match the most
recent delivery on its CPU. A store inside a handler can reopen a drain
obligation. A request that is only pending has no service frame.

The report binds the local check to the trace digest. The machine theorem
requires the exact projection of a valid execution through free, the old
implementation's lifecycle and hardware proofs, initially empty service
stacks and queues for the range, and a binding to one allocation generation.
It preserves the separate RAM and DMA observations for every byte across
later interleavings. A successful replay leaves pending requests, device
completion, posted writes, and binary binding as separate obligations.

### Pending interrupts and DMA at the same free

Add `vectors = [2, 3]` to the retirement pack to check pending requests
on those vectors and outstanding DMA across **all** devices. Supply the
following additional rows in the same JSON array, including traffic
outside the range and on other vectors.

| Event | Row |
| --- | --- |
| Request | `["irqRaise", device, vector]` |
| DMA read submission | `["dmaRead", device, iova, physical, 1]` |
| DMA write submission | `["dmaWrite", device, iova, physical, 1]` |
| Completion | `["dmaCompletion", device, transaction]` |

A repeated request can coalesce before delivery. A new raise during
service can leave a pending bit even after every handler returns. The
checker tracks each selected vector and also checks the nesting order
across vectors on each CPU.

Submissions pin their translated physical byte. They omit the transaction
ID, so a completion on a busy device may belong to a different transfer.
After an in-range submission, that device must drain at least once before
free. Later disjoint transfers can remain outstanding. An inbound
`dmaRmb` cannot satisfy an outbound publication obligation.

The theorem requires initially clear pending bits on the selected vectors,
an empty transfer ledger, coherent completion semantics and the exact
projection through free. Under the old implementation and lifecycle
premises, every later reachable state has no pins in the region and
preserves both byte observations. Fresh interrupts are possible.
The CLI checks local evidence only. It does not establish that the trace
can execute, discharge posted writes or bind a binary to the projection.

### Read-only interrupt snapshots

Set `snapshot_vectors = [2]` in the **livepatch** pack's `[equiv]` table
and supply the extended retirement pack above. Each selected vector must
occur in a delivery and belong to the retirement pack's `vectors`. The same
trace covers every invocation and the eventual free.

A request may arrive while a CPU still has buffered stores. At delivery
all CPUs must have drained the range and no device may still pin it.
Until the matching return on that CPU the range must remain free of
stores, atomic updates and DMA pins, including read-only pins. Disjoint
transfers may complete. Nested interrupts and a second CPU servicing the
same vector keep the original snapshot in force. A later fence or drain
at free cannot repair an earlier violation.

For a matching execution, each byte load in that interval sees the RAM
value at delivery. The device observation remains stable separately.
A load covered by the allocation cannot occur after free. The theorem
also gives the retirement guarantees above. The fixture supplies local
evidence only. It leaves the old implementation, controller and memory
projections, device contract, physical trace and binary binding open.

### Posted queues at delivery and release

In a retirement pack with `vectors`, add `readbacks = [[7, 48], [8, 56]]`
to select one flush register per device. Include all of the following
events in the same JSON trace, including accesses by other CPUs.

| Event | Row |
| --- | --- |
| MMIO write | `["mmioWrite", cpu, device, address, width, value]` |
| MMIO read | `["mmioRead", cpu, device, address, width, value]` |
| Port output | `["portOut", cpu, port, width, value]` |

Widths are in bytes. The value must fit the width and the 64-bit event
field. Each queue starts unknown. An output to a port invalidates all
queue evidence because the label omits the destination device. An MMIO
write invalidates the named device. Only a matching readback reestablishes
that its queue is empty. Every declared queue must be empty immediately
before each selected delivery and at release. A raise may precede the
readback. A later readback cannot repair an early delivery.

The reclamation and optional snapshot proofs use the CPU, interrupt and
DMA events projected from that same trace. Each device specification and
its queue semantics remain explicit obligations. The local certificate
does not establish that the trace occurs in the linked image.

`Klean.Lifecycle.Readback.contract_satisfied` lifts a family of such proofs
to a machine contract for arbitrary allocation counts. It requires coverage
of every actual transition into the freed state, including interference,
as well as the implementation link, initial conditions and physical range
bindings. The contract rules out later CPU, handler and DMA accesses.
The queue checks apply at the specified boundaries only.
