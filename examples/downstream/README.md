# Using Klean from a Lean package

From the repository root, run

```sh
lake --dir=examples/downstream --keep-toolchain build
```

This package requires only the local Klean checkout. It shares the root
`.lake/packages` directory and keeps its own generated manifest out of Git.
The root manifest pins the transitive dependencies to Git revisions.

`Consumer.lean` uses ProofCert's program type, the generic JIT bounds,
x86lean, LNSym and bpflean in one module. It also calls the helper theorem
by named arguments. The interrupt certificate rejects a missing frame premise, and the ledger
check rejects a new assumption in a second word. The CLI/STI subrelation
supplies the frame proof for the shadow certificate. The fetched AArch64
NOP trace preserves every compiler marker. The port trace transfers each
hardware event and compiler marker under a typed device response premise.
The CPUID trace requires a platform response refinement and proves that
every completed repetition carries the hardware fence followed by the
declared compiler barrier. The WRMSR trace checks the canonical bytes and
the update to GS_BASE, including the segment base used by the instruction
interpreter. The IDT bound rules out successful delivery
when even the last byte of a gate is out of range. The repeated store trace excludes
a compiler fence while RCX is nonzero.
The interrupt and instruction sequence proofs cover AArch64 fetch,
masked HLT, protection keys, counter reads, refused MSR transfers and
debug register writes. A denied byte prevents a partial scalar store.
A failed division retains the exception event across silent steps without
retiring a compiler barrier or changing software control.
The system call trace allows arbitrary intervening handler steps. Restoring
RCX and R11 recovers the continuation and interrupt enable bit, while RAX
comes from the handler. A noncanonical RCX blocks successful SYSRETQ.
AxiomGate audits all 32 results.

`broadcastTrace` combines fetched INVLPGB and TLBSYNC sites with checked
scalar and literal rows. A response may arrive between any two instructions.
The issuing CPU must reach the synchronization site with a memory clobber
and the required access drain. The theorem covers selected final translations
under stable tags and no refills. It does not establish progress.

`jitTrace` takes a checked PC index, a finite list of rows, register and
byte address maps, and a guest transition rule. Use `Solver.Isa.Jit.X64.backend`
or `Solver.Isa.Jit.A64.backend` to supply the instruction semantics.
The index rejects duplicate addresses and mismatched bytes. Only the
final row of an inline site carries its clobbers. The trace
theorem requires the projected writes and successor PC to implement
each selected guest family. Fetch, defined execution and table coverage
are explicit boundaries. Linking an emitted image and establishing
progress or guest equivalence require separate evidence.

For guest operations that span several retirements, use
`Solver.Isa.Jit.Expansion.X64.mixed` or `Solver.Isa.Jit.Expansion.A64.mixed`.
Rows use `Sum.inl` for existing scalar operations and `Sum.inr` for literal
operations. Mark only the final row of each expansion. The `groupedTrace`
theorem checks guest steps against the ordered writes and yields an
uninterrupted host trace with the same visible events. The `literalTrace`
example starts from a single x86 byte interval and two PC bindings.
Arbitrary interrupt interleavings still require a separate grouping proof.

## Checking linked assembly

For a fixed-address ELF64 little-endian executable, pass the binary as a
`ByteArray` and disassembled instruction spans as a `List (Word × Bytes)`
to `Solver.Isa.Jit.Elf.assembly`. Use `Elf.x64 p` or `Elf.a64 p` for the
target. Each PC is a linked virtual address. The `keep` predicate selects
the bytes that must remain stable. The checker requires every byte of
each instruction to be selected, file-backed and in one executable
segment. An empty input, unsupported instruction, duplicate PC or byte
mismatch rejects the entire list. Track uncovered spans separately.

The additional audited result `assemblyFetch` shows how to recover the bytes at any reachable state
after ideal loading under an explicit protection premise. For annotated
inline code use `Elf.bind` with typed rows carrying the final compiler
clobber. `Elf.Valid.simulation` preserves environment steps and markers.
`Elf.Valid.guest` transfers CPU traces using the same register map, memory
map and family obligations as `jitTrace`.

Instruction boundaries, source attribution, coverage of reachable PCs,
address translation, execute permissions, runtime patching and instruction
port coherence need independent evidence. A successful check alone does
not establish a whole-program result.

For a complete scalar leaf, `bootReturn` consumes a `Leaf.Closed`
certificate after a boot exit on a relocated image. The relocation
table must avoid the sealed footprint, which covers the entire leaf.
The caller supplies the entry state and boot exit evidence. The result
is a `ContractSatisfied` proof on the leaf machine.
