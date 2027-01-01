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

The offline smoke runs the same checkers on seven freestanding functions.
It includes a missing release, a syscall interface and two byte buffers.
A byte copy closes access ordering while retaining a load assumption for
the defined-store property.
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

## Measured baseline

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
| Defined shared stores | 1,843 | 41 | 41 | 18 |
| No read after write | 1,843 | 29 | 29 | 29 |
| Inline assembly sites | 914 | 152 | 29 | 0 |
| Fixed buffer bounds | 4 | 4 | 0 | 0 |

Rows overlap. Each SSA property is checked against the emitted function on
`Klean.Llvm.Effect.Hardware.machine`. Closure here covers that property at
LLVM level only. Translation to the linked ELF and correctness of the C
implementation remain open. For example, `memcmp` has a read-only receipt.
This says nothing about the validity of its input ranges. Of 41 defined-store
receipts, 23 retain a software contract on loads.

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
All 914 lack binary binding. The 757 unresolved sites split into 504
`MissingPrivilegeSemantics`, 252 `IsaContractDebt` and 1
`ControlFlowLiftingDebt`, with zero interrupt or device cases. The syscall
pack identifies the assumed register interface. All 504 syscall sites use
a fixed accumulator input (`{ax}`) where the current checker requires a
tied input (`0`). Matching the pack supplies no proof of the syscall.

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
| SSA emission | 4 | 4 |
| Residual load contract | 23 | 0 |
| Total open | 1,825 | 1,814 |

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
