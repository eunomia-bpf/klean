# BusyBox 1.37.0 with musl 1.2.5

This target builds the [upstream BusyBox release](https://busybox.net/downloads/busybox-1.37.0.tar.bz2)
out of tree. It runs the unmodified executable with the shared musl loader
and checks the bytes written to stdout by `busybox echo hello world`.
The observed output was `hello world` followed by one newline. The execution
used the host Linux kernel. Console delivery through a UART remains open.

## Reproduce

Use x86-64 Linux, Python 3.12+, GNU Make, a host C compiler, Clang, GNU
binutils, Linux userspace headers, and the pinned Lean toolchain. Run from
the repository root with the Lean libraries and the `klean-extract` and
`klean-solve` executables built. Choose an external directory without spaces
for both targets. With an existing [musl build](../musl/README.md), set
`targets` to its parent and skip the first two commands.

```sh
targets=$(mktemp -d)
python3 usecases/musl/scripts/build.py "$targets/musl-1.2.5"
make -C "$targets/musl-1.2.5/build" lib/crt1.o lib/crti.o lib/crtn.o
python3 usecases/busybox/scripts/sweep.py --target-dir "$targets/busybox"
```

Use `--musl-dir DIR` if musl is elsewhere. The sweep fetches the archive
in [busybox-pin.json](busybox-pin.json) if absent and compares both source
trees to their archives. It starts with `allnoconfig`, enables the multi-call
executable and applets, and runs `oldconfig`. Clang uses musl headers and
startup objects. The sole shared dependency is `libc.so`. To run the
executable independently, use the same loader explicitly.

```sh
"$targets/musl-1.2.5/build/lib/libc.so" "$targets/busybox/build/busybox" --list
"$targets/musl-1.2.5/build/lib/libc.so" "$targets/busybox/build/busybox" echo hello world
```

`build/busybox` points to the unstripped ELF64 executable. The compilation
database in `build/` comes from Kbuild's recorded target commands. The
sweep reuses this build directory and prints a fresh report directory
for each run. Its `coverage.json` records the configuration, input digests,
dynamic imports, indirect sites, property counts and outstanding obligations.
It retains the build log, IR, extraction inventory, layouts, assembly sites,
solver reports, region manifest and range proofs alongside the summary.

For the offline CI check, run `python3 usecases/busybox/ci/smoke.py`.
It compiles and links a freestanding command table, a syscall wrapper and
two handlers, then checks the resolved targets, SSA certificates and linked
system entry. It needs neither release archive.

## Measured build

With Debian Clang 19.1.7, GNU ld 2.44 and Lean 4.35.0, the executable
listed `ash`, `cat`, `echo`, `false`, `grep`, `init`, `sh` and `true`.
The following SHA-256 values identify the measured files.

| File | SHA-256 |
| --- | --- |
| BusyBox | `214d6e2a4c62ec7a3cf49396f8fa49b344787cab13029fc6c29dba73d8a5d1ee` |
| musl libc.so | `cf328dd024800c022991f639ee914b5c3da0cd071dba9d7d851f0a12b899f752` |

The ELF imports **119 functions and 7 objects** matching musl exports.
These are link dependencies. A single echo invocation can use a subset.
The C inventory includes every compiled archive member, including code
discarded by the linker. Five separate assembly inputs have compilation
records outside the 148 C translation units. Extraction recovered all
676 LLVM definitions, with 58 inline assembly sites and zero unknown operations.

### Imported function jumps

The sweep records `import_jumps` separately from the linked function entry
union. Run `python3 tests/binary/test_linked_jump.py` for an offline shared
object fixture with a nonzero load bias and incorrect slot and byte proposals.

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Imported functions with a jump through a relocated pointer | 119 | 119 | 119 | 119 |

This replay used BusyBox SHA-256
`38b08d1b9e162449ddc3754afd546f16d7585bd7301c0aaade74570d59848d0a`
and musl SHA-256
`d5fc827a856c33d4fb8d267d560c906558ebaca0255f12992ce573dcdd8644b9`.
The procedure linkage table (PLT) contained 117 jumps through
`R_X86_64_JUMP_SLOT` relocations, including those labeled `write`, `exit`
and `_exit`. Two more jumps in `.plt.got` used `R_X86_64_GLOB_DAT` slots.

Lean reads the executable mapping and dynamic relocation sites from the ELF.
For each proposed jump, `Solver.Certificate.LinkedJump.verified` checks
the instruction and its signed displacement. In the sequential x86 model,
one step from the jump reaches the canonical address installed in the slot,
preserving general-purpose registers, flags and memory. The same patched
store supplies the instruction bytes and the pointer.

Names come from the dynamic symbol inventory. The proof leaves open which
address the loader chooses, whether the slot stays unchanged until the
jump, which stubs an invocation reaches and what the destination does.

### Emitted SSA

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| SCC ReadOnly | 676 | 36 | 36 | 36 |
| SCC StepBound | 676 | 23 | 23 | 23 |
| Cutpoint StepBound | 676 | 23 | 23 | 23 |
| Cutpoint Dispatch | 676 | 20 | 20 | 20 |
| Cutpoint DefinedStores | 676 | 3 | 3 | 3 |
| Cutpoint AccessOrder | 676 | 4 | 4 | 4 |
| Reduced product, defined selectors | 676 | 28 | 28 | 28 |

`flow scc` found 646 strongly connected components, including 10 recursive
components. The graph resolved 3 of 33 indirect sites. In particular,
the eight slots of `applet_main` gave seven distinct targets at
`run_applet_no_and_exit` because `ash` and `sh` share a handler.
1,591 call sites across the full graph remained unresolved. The SCC
properties refer to emitted SSA with symbolic imports. Dispatch and
the reduced product concern defined branch and switch selectors.
Physical table binding and the behavior of the selected handler remain open.

### Linked ELF

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Writes confined to stack pushes through return | 321 | 14 | 14 | 14 |
| Constant return register | 321 | 2 | 2 | 2 |
| Fixed direct tail destination | 321 | 11 | 11 | 11 |
| Constant syscall number at entry | 321 | 0 | 0 | 0 |
| Direction flag discipline | 321 | 167 | 167 | 167 |
| Local control flow | 321 | 161 | 161 | 161 |

`asm --linked` reported **LinkedBinaryClosed = 24** distinct entry
addresses across the first four overlapping rows, including 21 entries
paired with SSA. Eleven of the 14 frame proofs exclude all writes.
The last two rows independently count sized function ranges. The generic
`Solver.Binary` replay checks the ELF load map, symbol extent and instruction
bytes in Lean. The direction property starts with DF clear. Local control
flow checks instruction successors within the range and allowed exits.
Neither range count contributes to the entry union.

Closure is relative to each row. No row establishes compiler equivalence,
all dynamic relocations, musl contract discharge, Linux syscall handling
and return, memory translation, interrupts, or a hardware output trace.
