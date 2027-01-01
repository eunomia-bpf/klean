# Inline assembly replay

Run the extractor tests from the repository root with Lean, Clang and
`llvm-mc` on PATH. Both LLVM targets must be available. No kernel build
is needed for these tests.

```sh
lake build
python3 -m unittest discover -s tests/extractor
```

## Struct fields after inlining

With Clang debug information, `kernel_extract.py --json` reports
`gep_fields` for byte offsets that start at a known member. For example,
an inlined function taking `&record->pair` may reuse the register for
`record` when `pair` is its first member. The same register then has two
declared types.

For these conflicts, `via: "dbg_frame"` identifies an annotation selected
using the GEP's subprogram and exact `inlinedAt` location. The variable's
scope must enclose the use. Conflicts within that instance and incomplete
scope chains leave the field unresolved. The offset is relative to the
selected struct. This choice applies only at the GEP and never propagates
through a pointer load. Field annotations describe debug layouts and do
not establish pointer provenance or change Lean execution.

## Indirect call sites

Use the same compilation database and scratch directory for both reports.

```sh
python3 extractor/llvm/extract.py --build-dir "$BUILD" --work-dir "$WORK/ir" \
  --jobs 4 --json "$WORK/sites.json" &&
python3 solver/flow/cache.py --build-dir "$BUILD" --work-dir "$WORK/ir" \
  --cache "$WORK/flow.sqlite" --graph-only --graph-jsonl "$WORK/graph.jsonl"
```

In `sites.json`, each non-assembly call has a source, caller, block and
zero-based instruction index. The operand keeps its LLVM spelling. A call
through `%cb` has a null `callee`. A call to `@indirect` has the string
`"indirect"`. For indirect calls, `callees` lists names from the module's
`!callees` attachment. A null field means no usable list. An empty list and
null slots within a list are preserved separately.

The graph groups indirect calls with the same operand and list in each
function. Each named entry in `candidates` records symbol resolution and
a contract hash. A change to a listed contract invalidates the caller's
cache entry. Alternatives do not increase the call count or turn a pointer
call into a direct Flow action. Neither the metadata nor the local proof
establishes which target runs. Lean retains register callees as
`Callee.indirect`. The evaluator has no pointer dispatch and the compact
syntax still uses a placeholder for unsupported constant expressions.

## Linux 7.4.0+ inline assembly hardware specification report

[Aggregate counts](linux-7.4-asm.json) use the same compile database as
the [whole-kernel scoreboard](../../docs/whole-kernel-scoreboard.md).
Set `BUILD` to the existing build directory and `WORK` to an empty scratch
directory. Use the [counter bindings](preempt.toml) to reproduce the
original site kinds. The input digest includes absolute source paths.

```sh
python3 extractor/llvm/extract.py --build-dir "$BUILD" --work-dir "$WORK/ir" \
  --jobs 1 --pack tests/extractor/preempt.toml --asm-jsonl "$WORK/sites.jsonl" &&
python3 solver/isa/discharge.py "$WORK/sites.jsonl" --json "$WORK/report.json" \
  --mapping "$WORK/index.jsonl" --lean-dir "$WORK/proofs"
```

The index maps each source, function, block and instruction to its category
and, where applicable, a key in the report's `instructions` table.
`site_sha256` covers the full input record including operands and constraints
using sorted keys and compact JSON. The replay also accepts a nested
`Asm.Key` with `source`, `function` and `site`, normalizing to the flat
layout for this digest. Each distinct canonical instruction is assembled
once. Lean checks shards of up to 32 instructions. AxiomGate checks the
general effect theorem together with its encoding proof or concrete replay. Omit `--lean-dir`
to discard the shards.

The aggregate compares the same ordered 22,069 sites with `b5a99eb`.
The 218 distinct certificates cover 21,677 local sites (98.22%).
Of the 392 remaining sites, 255 lack ISA contracts, 108 need control-flow
lifting, 10 need privilege semantics, eight need interrupt semantics and
11 need device semantics. All 22,069 sites still lack binary binding.
The two machine verification tiers remain at zero for this artifact.

Seven INVLPGB sites enqueue descriptors without a compiler barrier.
Twelve TLBSYNC sites carry a memory clobber. The checker accepts exact
encodings and fixed register constraints. The trace proof allows reordered
responses and checks completion by the issuing CPU. It covers final
translations with stable page sizes and tags and no refills. Feature
support, descriptor legality, access drain, faults, higher-level caches,
nested translation and binary correspondence remain external.
See the [instruction reference](https://www.scs.stanford.edu/~zyedidia/docs/x86/amd-manual-v3.pdf#page=429)
for descriptor fields and the [synchronization rule](https://www.scs.stanford.edu/~zyedidia/docs/x86/amd-manual-v3.pdf#page=527).

Five previously covered SYSCALL sites check the tied accumulator, fixed arguments,
RCX/R11 clobbers and the exact instruction bytes. The entry event uses
incoming RAX. Handler execution, exceptions, register binding and return
remain external. A completed trace requires a fetched SYSRETQ, enabled
EFER.SCE, kernel mode and a canonical restored RCX. Only this trace
includes the requested compiler marker after the return event.

The 21 previously covered sites use double-width arithmetic (10 MUL and 11 DIV).
The register form checks the fetched bytes and both outputs. A divide
error enters the supplied gate at vector zero with the original return PC.
Only successful retirement emits the requested compiler marker.
Register allocation, selection of a memory operand, the physical exception
stack and handler execution remain external. A local certificate includes
the fault case and does not establish that the divisor is safe.

Seven previously covered sites materialize a register literal with MOV followed by NOT.
The same rule accepts INC, DEC and NEG with a flags clobber. One initial
byte interval supplies both fetches. Two PC bindings place the compiler
marker on the final retirement. The register assignment, execute permission,
physical coherence and linked image remain external.

Three other sites use tied 32-bit or 64-bit arithmetic sequences.
Lean checks the concatenated canonical bytes and threads the full CPU
state through each operation, including carry into ADC. With the PC and
fetch bindings, `X64.Arithmetic.block` yields a machine step per operation
and the requested compiler marker on the final step. Register allocation
and binding to the linked image remain external.

The previous comparison against `51c6c33` added 412 sites across seven groups.

| Instruction family | Sites | Checked effect and remaining obligations |
| --- | ---: | --- |
| HLT and STI followed by HLT | 8 | A selected maskable request waits through the STI shadow when IF was clear. Other wake sources and arbitration remain external. |
| CMP followed by CMOV or SBB | 106 | Separate retirements preserve the comparison flags across immediate interrupt return with an intact frame. Operand allocation and arbitrary handlers require evidence. |
| RDPKRU and WRPKRU | 25 | Register checks and cached permission faults use the supplied page key. Feature availability and extended state restore remain external. |
| Timestamp and performance counters | 67 | Each path checks register updates and any LFENCE retirement. The platform supplies responses, selector validity, ordering and patch selection. |
| MSR transfer and status clear | 65 | Success retires XOR. A refused transfer enters the general protection gate at the original PC. Access policy, other MSR side effects and handler recovery remain external. |
| Debug register transfers | 41 | General detect blocks successful transfers. DR6 and DR7 write policies, debug exceptions and breakpoint matching remain external. |
| Faultable scalar MOV | 100 | A denied byte prevents a partial store. Retry and fixup use distinct return traces. Translation, handler frames and binding the fixup table to linked code remain external. |

The 25 standalone `REP STOS` sites use a separate step per element.
A zero count advances RIP and emits the requested compiler barrier.
On a page fault the completed stores remain visible in the local virtual
byte view, with RCX, RDI and the saved RIP identifying where to resume.
The caller supplies byte permissions and the fault gate. Instruction
selection, physical coherence, interrupt interleaving, other exceptions
and handler execution remain open.

Use `--previous-mapping old.jsonl` to compare two runs. Python checks the
ordered site digests and preserves existing categories. Each bit of a
64-site word marks an unsupported site. Lean checks inclusion of the new
masks in the old ones in `Residual.lean` and proves that every remaining
slot has the same proposition for any fixed assignment of assumptions.
This comparison covers local ISA gaps only. Dropping a machine assumption
from an existing proof requires separate evidence.

### Control transfers and platform interfaces

- A mapping entry's `cfg` lists paths with instruction IDs. A direct call
  carries its case-sensitive callee and continuation index in the same
  block. The CALL theorem checks the push and transfer, including rejection
  of a noncanonical target. Link resolution, callee behavior and return
  remain obligations. The aggregate counts call edges and distinct targets.
- `llvm_successors` preserves the declared fallthrough and label order.
  Branch destinations are LLVM labels or a zero-based `local_target` path
  index. Executable replacement sections must all translate. NOP padding,
  integer metadata, relocation and patch selection rely on the assembler
  and platform. Each instruction is checked separately. No proof of the
  patched layout or path composition is implied. Relative transfers use
  `llvm-mc` and `llvm-objcopy` for a resolved sample displacement.
- `x86System` counts 2,114 local interface checks separately from x86lean.
  The IF/shadow projection has a conditional `Solver.Core` proof. The
  machine-specific frame premise remains open for this artifact. CR and
  MSR operations expose typed requests, successful register effects and
  refusal. Platform access, exception handling, address translation and
  concurrency remain external. Locked CMPXCHG16B checks the aligned
  sequential outcomes with explicit support and memory access conditions.
- The 10 LIDT, seven LGDT, five SGDT and one SIDT sites transfer a
  16-bit limit and 64-bit base through the virtual byte view. The
  controller checks that the full gate fits the loaded IDT before
  successful delivery. Operand binding, physical coherence, gate decoding,
  stack selection and fault paths remain external.
- The 125 long-mode CPUID sites read EAX and ECX and zero-extend four
  32-bit results. Every destination must be an output or a clobber.
  Two sites leave the subleaf in incoming ECX. Each response depends on
  the processor, state, leaf and subleaf. The platform must justify the
  returned data. Seven 16-bit CPUID sites remain open.
- CPUID and the 13 MFENCE sites require an empty local store queue in the
  TSO fragment. The hardware fence and compiler barrier are distinct
  events. Of the 125 CPUID sites, 116 request the compiler barrier.
  The single-site trace proof checks their order on every completed
  repetition. It does not establish speculation control, code coherence,
  fault delivery or the sequence of sites in a linked program.
- The 1,190 CLI, STI, CR0/2/3/4 and MSR sites have a checked
  `machine_effect` for each canonical encoding. `SystemTransfer.simulation`
  preserves visible requests and compiler markers. `site_steps` binds the
  marker to the issuing CPU on a completed transfer. The proof accounts
  for FS_BASE and GS_BASE aliases and the configured TLB policy on CR
  writes. CR8 remains a decoder-only case outside this subset.
- The 74 STAC and 101 CLAC replacements check AC, preserve IF and the
  remaining flags, and retire one instruction on a live ring-zero CPU
  with SMAP support. Each empty path retains its compiler barrier with
  no retirement. Actual patch selection, executed padding, faults and
  permissions on subsequent memory accesses remain separate obligations.
- The 274 flags saves use PUSHFQ followed by register POP. The proof
  preserves the stack write and restores RSP assuming a successful stack
  access with no intervening write. The six INVLPG sites invalidate
  translations with the same platform page key on the issuing CPU.
  Remote TLBs remain unchanged. Bind page keys, CR invalidation policy,
  register indices and virtual memory to the actual platform separately.
- The 338 scalar IN/OUT sites use DX or an unsigned immediate byte. Each
  canonical encoding is checked against the instruction's direction,
  accumulator width and port form. A successful step requires a matching
  bus response and preserves its device and bus updates. The event carries
  the accumulator view after IN or before OUT. The mapping retains
  `device_spec = "external"` on these paths. The 11 remaining local device
  gaps are separate from this response premise. String I/O, implicit
  register dependencies and 16-bit targets remain outside this check.
- Four SWAPGS sites exchange both GS bases in kernel mode. SWAPGS and
  scalar port instructions consume the STI shadow and preserve IF and
  software control. Access faults and instruction binding remain external.
- The mapping records `compiler_barrier` and `binary_binding` per site.
  A memory clobber emits a compiler marker even for an empty template.
  A hardware event may precede this marker. The marker alone does not
  retire an instruction, consume an interrupt shadow or order hardware.
- `ud2` checks the intentional stop. It gives no evidence of a normal
  return. The disjoint residual categories identify a primary local
  blocker per template. Missing binary binding applies independently to all sites.

The scoreboard at `50d2d11` joined the continuation of a multiline
`callbr` with the rest of the function. The ordered subsequence ending at
the first `callbr` per function (`through_first_callbr`) matches all 20,436
sites from that revision on this IR. The current parser also sees 1,633
sites after those branches. The 45 standalone assembly inputs contribute
no LLVM functions. ARM64 tests are separate from the kernel totals.

## What is checked

- An empty side-effecting memory clobber with only clobber constraints
  emits zero instructions. The separate `emptyRegister` proof preserves a
  bound register value for one input or a tied output of the same type.
  The two memory ties remain open.
- On x86-64, LLVM assembles and disassembles a canonical AT&T instance.
  The translation to `X86.Instr` and LLVM's byte decoding are trusted.
  For arbitrary running states, Lean checks the general registers,
  memory, instruction pointer and stop status after `X86.step`. The
  concrete checks also exercise selected flags. The `lock` prefix is
  recorded for sequential execution. Indexed memory bit tests include the
  noncanonical address fault. A data effect can describe a fault and does
  not establish success on every state. Concurrency is outside this proof.
- On AArch64, Lean decodes the assembled word, proves error-free
  progression for any error-free state fetching that word, and checks a
  concrete `stepi`. Barriers and LSE operations retain encodings in the
  trusted category when the pinned semantics cannot execute them.
- `PrivAsmTCB` includes every unsupported case, even unprivileged
  instructions. Its reason counts are disjoint, with `callbr` taking
  precedence over alternatives. An assembly or Lean failure aborts the
  replay before publishing a new report.

Canonical operands stand for one register allocation and addressing form.
These proofs leave the correspondence to actual relocation values,
compiler constraints, clobbers and enclosing C contracts open.

## Cached Flow checks with resource rules

After `lake build`, use Python 3.11 or later and a current directory of
Clang LLVM modules. The [example pack](irq.toml) gives interrupt masking
the same resource name on x86-64 and AArch64.

```sh
python3 solver/flow/cache.py --work-dir "$WORK/ir" --cache "$WORK/flow.db" \
  --pack tests/extractor/irq.toml --graph-jsonl "$WORK/graph.jsonl"
```

Add `--build-dir "$BUILD"` to restrict the snapshot to the C files in a
compilation database. The pack replaces the default action mapping.
A library can supply its own rules, for example

```toml
[calls.borrow]
forbid_while = ["buffer"]
acquire = "buffer"

[calls.write]
requires = ["buffer"]

[calls.give_back]
release = "buffer"

[functions.write_header]
entry = ["buffer"]
exit = ["buffer"]
```

- `calls` matches a direct LLVM callee by its exact printed name without
  the leading `@`. `asm` matches an extracted `EnvSpec.Asm.Kind`, including
  sites on `callbr`. Rules apply across translation units. Unmatched sites
  and calls through pointers have no projected effects.
- Each site checks all `requires` and `forbid_while` guards before any
  `release`, then performs any `acquire`. Resource names are nonempty
  printable ASCII strings. Flow prepends acquired kinds and removes every
  occurrence of a released kind. Use a guard to exclude repeated acquisition.
- `functions` sets the ordered entry and return states for a definition.
  Each defaults to `[]`. An explicit contract also activates a definition
  without matched actions. Contracts do not insert effects at call sites.
- A `calls` rule may instantiate object identities from the direct call site.
  `{arg:N}` selects the zero-based printed operand and `{ret}` the call result.
  `"lock:{arg:0}"` tracks a lock per object; `"flags:{arg:0}:{ret}"` on a
  flag-saving call pairs with `requires`/`release` of
  `"flags:{arg:0}:{arg:1}"` on the matching restore, so a restore against a
  different object or a missing save fails. Unresolved placeholders report
  `unresolved-identity` and produce no certificate.
- Graph rows report `contract_origin`: `proved` only when the definition's
  own checked certificate discharged exactly its declared interface, and
  `assumed` for every unchecked or undeclared callee interface.
- Graph rows include the ordered `flow_actions` as pairs of zero-based
  block number and action. A guard failure reports `missing-required` or
  `forbidden-held`. Inspect statuses as well as the exit code. Only candidates
  go to Lean, and graph export alone checks no certificates.

For `requires` and `forbid_while`, the verifier scans edges and actions
grouped by source block. It checks guards in their original order against
the state at each action. `EnvSpec.FlowScan.guarded_sound` proves the same
`EnvSpec.Flow.check` statement used by the flat verifier. The scan rejects
out-of-order or out-of-range source blocks, even for an unreachable guard.

The local cache records the rule names each module can match, even those
absent from the current pack. Adding, changing or deleting a rule refreshes
only matching modules. Within them, the exact CFG, invariant, interface,
definition, direct callee contracts and checker identity determine reuse.

### Changes to LLVM struct layouts

In the graph, `ir_hash` includes the identified types referenced by each
function and their nested definitions. For example, widening an array
inside a struct can move a later field while leaving the text of its
`getelementptr` unchanged. The reader then needs a fresh check. Reordering
type definitions or editing an unrelated type leaves the reader's hash
unchanged.

This follows Clang's one-line LLVM type definitions and preserves type
names. An SSA value or block reference with the same spelling as a type
can cause an extra recheck. The hash skips debug annotations and does
not follow global variable initializers. A certificate still checks only
the projected Flow obligation.

### Binding assembly operands to globals

Pass the same TOML file to both tools with `--pack`. The extractor reads
the optional `[target]` and `[asm_globals]` tables. Flow also accepts
a target-only pack; it assigns no resource effects. For example, a library
can designate a counter and check for a release without a prior acquisition.

```toml
[asm_globals]
depth = "preempt"

[asm.preemptInc]
acquire = "pinned"

[asm.preemptDec]
release = "pinned"
```

The key is the exact LLVM symbol spelling without `@`, including any
LLVM quotes. The binding applies in every unit. The supported role
`preempt` classifies single x86-64 AT&T GS-relative increment, decrement,
add, subtract, read, exchange-add, compare-exchange, AND and OR templates.
The memory constraint referenced by the template must point directly to
that global. An unbound access stays `unknown`, including when no pack is
supplied. Existing users of `preempt*` kinds should supply the binding
when regenerating reports or replaying Flow rules.

The [example](preempt.toml) also forbids nested acquisition. It projects
increments and decrements onto a binary resource. The other operations
retain their site kinds but have no actions in this example. This checks
the projected local paths only. It does not establish counter arithmetic,
the meaning of a global, or instruction effects. Changing a binding refreshes
only units whose selected actions change, including transitions to or from
an `asm.unknown` rule.

`EnvSpec.Flow.check_sound` proves that the guards hold on every finite
walk from a certified block state. The theorem is about the projected CFG.
The mapping from IR to actions is trusted. For example, the sample pack
does not account for saved interrupt flags, conditional restoration or
the initial hardware state. An inconclusive projection alone establishes
no source defect.


### Explicit target conventions and resource effects

The extractor and both Flow commands accept the same optional target table:

```toml
[target]
err_ptr_range = [-31, -7]
untrusted_addrspaces = [2, 9]
stack_limit_bytes = 2048
```

Bounds are inclusive and ordered integers. Address spaces are distinct unsigned
24-bit LLVM identifiers; order is insignificant. The stack limit is a positive
byte count. Booleans, unknown target fields and malformed values are rejected.
Omitted settings remain unspecified: there are no platform defaults.

Extraction reports and graph rows preserve the effective target conventions.
Every convention participates in function fingerprints and cache selection;
changing one rechecks all active local obligations. Unrelated resource rules
still preserve receipts. Conditional acquisitions can use the error range.
Flow certificates cover resource and guard safety on the projected CFG.
Address-space and stack conventions remain inputs for downstream checks.

Neither `solver/flow/solve.py` nor `solver/flow/cache.py` infers resource effects
from symbol names. Without `--pack`, graph export remains available and Flow
functions are inactive. Supply explicit actions and function entry/exit
contracts to analyze them. For example, a blocking operation can declare
`forbid_while = ["busy"]`; any arbitrary resource name works. The underlying
Flow exclusion primitive checks explicit `ban:<resource>` actions. The former
implicit `sleep` classification has no special meaning. Both commands use the
same projection, invariant inference and guarded certificate renderer.

### Conditional acquisition

A direct call can acquire a resource on one outcome.

```toml
[calls.pthread_mutex_trylock]
cond_acquire = { on = "zero", resource = "owned" }
[calls.pthread_mutex_unlock]
release = "owned"
```

Use `zero` or `nonzero` for a direct Boolean branch or equality test
against integer zero, and `nonnull` for a pointer test against null.
`not_is_err` requires `target.err_ptr_range` and a pointer comparison
whose true or false set exactly matches those inclusive bounds. The
integer literal in the pointer conversion must match the integral
pointer width from the module's data layout.

Flow follows the SSA result to the conditional branch in the same block.
A comparison may put the constant on either side. An intervening call,
an unmatched predicate or identical branch targets leave the obligation
at `unsupported-condition`. The verification bridge rejects such a projection.
The successful edge passes through a fresh acquisition block so unrelated
predecessors of a shared destination retain their original state.
Both paths enter the same existing Lean invariant check. LLVM lowering
and the declared callee effect remain trusted inputs.

Graph rows report `conditional_edges` with the original block, symbol, rule
and successful arm (`t`, `f`, or null when unresolved). For a candidate,
`flow_actions` includes the new block's action. Function-level Clang
`btf_decl_tag` strings appear in `btf_decl_tags` on tagged graph rows and
in the extraction report keyed like `function_hashes`. They retain LLVM
string escapes and supply no implicit effects.

### Streaming LLVM and DWARF layouts

`extractor/llvm/extract.py --layout-jsonl layouts.jsonl` emits one source-qualified
type record at a time, independently of function export. Records with
`format = "llvm"` preserve named LLVM type bodies. Records with
`format = "dwarf"` preserve local type references, tags, names, available size
and alignment in bits, and structure members with bit offsets, storage sizes,
flags and declared type references. References are local to their `source`.
Use that pair for identity, including duplicate names and anonymous types.

A structure's `complete` flag requires a size and a fully decoded member list;
forward declarations and unsupported lists remain incomplete. Bit-field flags
remain explicit. Missing sizes or alignments remain absent, rather than being
inferred from a target convention.

With an explicit LLVM data layout, fixed-size records also include
`size_bits`, `align_bits`, `packed` and ordered `members` with LLVM
`type_ref`, `offset_bits` and allocation `size_bits`. These slots can
include explicit padding. The calculation handles nested records, arrays,
integer and floating scalars, and address-space-specific pointers.
Missing layouts, undefined types and unsupported elements such as scalable
vectors leave the LLVM body without computed offsets. When available,
physical slots must agree with DWARF sizes and offsets before a typed GEP
uses member ordinals. Neither description establishes pointer provenance.

The target tests compile POSIX resource calls and ordinary C structures on
x86-64, AArch64 and i386, compare DWARF layouts with Clang `sizeof` and
`__builtin_offsetof` constants, and replay generated Flow certificates.
