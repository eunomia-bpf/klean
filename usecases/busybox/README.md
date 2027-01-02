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

Use `--musl-dir DIR` if musl is elsewhere. The sweep records the SHA-256 of
each downloaded or cached release as provenance metadata only, alongside
the pinned value, without blocking download, unpacking, or comparison
against an existing source tree on a mismatch. The [BusyBox pin](busybox-pin.json) uses the
[upstream checksum](https://busybox.net/downloads/busybox-1.37.0.tar.bz2.sha256).
The [musl pin](../musl/musl-pin.json) also applies to the headers used here.
The build starts with `allnoconfig`, enables the multi-call
executable and applets, and runs `oldconfig`. Clang uses musl headers and
startup objects. The sole shared dependency is `libc.so`. To run the
executable independently, use the same loader explicitly.

```sh
"$targets/musl-1.2.5/build/lib/libc.so" "$targets/busybox/build/busybox" --list
"$targets/musl-1.2.5/build/lib/libc.so" "$targets/busybox/build/busybox" echo hello world
```

On hosts that allow tracing, add `--trace-echo` to the sweep command.
This runs the same echo invocation under `strace` and saves `echo.strace`.
Among `write`, `writev`, `exit` and `exit_group`, the smoke expects one
successful 12-byte write to fd 1 matching the captured stdout, followed
by `exit_group(0)`. It also checks the process status and empty stderr.
The report records those two lines in `runtime.echo_syscalls` or `null`
when tracing is off. These host observations add no proof coverage.

`build/busybox` points to the unstripped ELF64 executable. The compilation
database in `build/` comes from Kbuild's recorded target commands. The
sweep reuses this build directory and prints a fresh report directory
for each run. Its `coverage.json` records the configuration, input digests,
dynamic imports, indirect sites, property counts and outstanding obligations.
It retains the build log, IR, extraction inventory, layouts, assembly sites,
solver reports, region manifest and range proofs alongside the summary.

For the offline CI check, run `python3 usecases/busybox/ci/smoke.py`.
It compiles and links a freestanding command table, a syscall wrapper and
two handlers, then checks the resolved targets, SSA certificates, ordered
ELF slots and linked system entry. A second fixture links a caller
against a small shared object. It exercises both function relocation kinds
and rejects changes to the proposed name, symbol indices, relocation site,
kind, address and size. The fixtures need neither release archive.
Run `python3 tests/binary/test_linked_array.py` to check a repeated target,
two imported functions and rejection of reordered, shortened and misnamed
proposals. The test checks adjacent writes and one-byte overlaps at both ends of
the table and a destination function. It also covers address wraparound
and a code mapping truncated by one byte. It installs the two imports in
reverse order with a nonzero load bias, checks both resulting pointers,
and rejects duplicate, partially overlapping or wrapping slots. In the
same installed memory it checks the addresses and code bytes for all
three dispatch slots and fetches through both import pointers. A separate
sequence writes one slot twice and checks the last zero-filled byte of
each image and an address outside both images.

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

### Emitted SSA

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| SCC ReadOnly | 676 | 36 | 36 | 36 |
| SCC StepBound | 676 | 23 | 23 | 23 |
| Cutpoint StepBound | 676 | 23 | 23 | 23 |
| Cutpoint Dispatch | 676 | 20 | 20 | 20 |
| Cutpoint DefinedStores | 676 | 3 | 3 | 3 |
| Cutpoint AccessOrder | 676 | 6 | 6 | 6 |
| Reduced product, defined selectors | 676 | 28 | 28 | 28 |

`flow scc` found 646 strongly connected components, including 10 recursive
components. The graph resolved 3 of 33 indirect sites. In particular,
the eight slots of `applet_main` gave seven distinct targets at
`run_applet_no_and_exit` because `ash` and `sh` share a handler.
1,591 call sites across the full graph remained unresolved. The SCC
properties refer to emitted SSA with symbolic imports. Dispatch and
the reduced product concern defined branch and switch selectors.
The SSA checks alone leave the pointer values and handler behavior open.

### Initial dispatch table

The sweep reads the ordered LLVM initializer and proposes ELF symbols for
each slot. `Solver.Certificate.LinkedArray.verified` checks the ELF load map,
the 64-byte object and the exact names, extents and executable mappings of
its destinations. For any prior x86 memory, loading an in-bounds slot from
the initial store gives the corresponding function address.

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Initial absolute function slots | 8 | 8 | 8 | 8 |

The `dispatch_table` record in `coverage.json` keeps the ordered destinations
and matching SCC sites. Slot 2 (zero-based) held `echo_main`. Slots 0 and 6
both held `ash_main`, giving seven distinct addresses. Matching the SCC
target set is a separate consistency check. These eight slots do not add
to `LinkedBinaryClosed`, which counts entry addresses.

The table lies in an initially writable load segment. The initial load
theorem concerns the fixed-address ELF before runtime fixups.

### Dispatch after function relocations

The combined replay on the measured build above checked **119 distinct
function relocation sites** against the same 64-byte table. These include
117 `JUMP_SLOT` and two `GLOB_DAT` sites.

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Dispatch slots preserved across function relocation writes | 8 | 8 | 8 | 8 |
| Slots fetching the original function bytes after those writes | 8 | 8 | 8 | 8 |

`Solver.Certificate.LinkedArray.preserved` uses the initial array proof
and the import receipts for the same executable. Lean checks that each
eight-byte write fits in the address space and misses the entire table.
For any sequence of such writes, in any order and with any values, every
in-bounds index still loads its original named destination. The sweep saves
the proof in `imports.proof` and reports the slot count separately under
`dispatch_table.preservation`. These slots add no linked entry addresses.

The same replay verifies that each function fits inside the executable
load segment and that all 119 write sites miss its entire extent.
`Solver.Certificate.LinkedArray.preservedCode` loads the pointer and
fetches from that address in the same post-write x86 memory. For any
in-bounds byte range within the selected function, the fetch equals the
corresponding bytes in the executable. For slot 2 this covers all 184
bytes of `echo_main`. The `dispatch_table.code_fetch` row counts slots,
so the two slots sharing a handler count separately.

The proof leaves open whether the loader makes only these writes, how it
handles the seven imported objects, and whether later execution changes the
table or code. Command selection and the selected handler's output also
remain open.

### Function imports

The sweep writes the proposals and both input digests to
`coverage.json` under `function_relocations`. To replay the certificates
with the original binaries still in place, run
`lake env lean -DwarningAsError=true --stdin < "$report/imports.proof"`
with `report` set to the printed report directory.

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Function relocation matched to an executable definition | 119 | 119 | 119 | 119 |

The import replay used BusyBox SHA-256
`763e721736fcb0ec675bd178db5a241cd9346dac51715dafd7329a1c5212f409`
and musl SHA-256
`da100e57a72dcad6be7cdb6815371936eba5b8fcdd7ffdc43a5a69e23e5c43f2`.
It covered 117 `JUMP_SLOT` and two `GLOB_DAT` function relocations.
The seven imported objects are outside this count.

For each row, Lean checks the zero-addend RELA record, a writable
eight-byte slot in the client load map, the undefined function symbol,
and an exact name match in the provider's dynamic symbol table.
Both symbols must have default visibility and global or weak binding.
The definition's section and executable load segment must agree on the
file offset. The proof relates the declared bytes to initial memory at
the link address. For six zero-sized symbols it covers only the entry byte.

### Function slots after installation

The combined dispatch replay uses the BusyBox and musl digests in
[Measured build](#measured-build). It checks the full list of function
relocations for duplicate sites, partial overlap and address wraparound.

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Function slots reading the provider address plus bias after installation | 119 | 119 | 119 | 119 |

`Solver.Certificate.LinkedArray.installed` starts with arbitrary x86 memory
and a common provider load bias. It writes each listed slot once, in any
order. In the resulting memory, an eight-byte read at every listed site
returns that symbol's checked link address plus the bias modulo 2⁶⁴.
The sweep reports this under `function_relocations.installation` separately
from the eight dispatch slots and the `LinkedBinaryClosed` entry count.

The theorem describes the specified writes. Runtime symbol lookup,
versioning, interposition, valid placement of the provider, the loader's
actual writes, later pointer stability and callee behavior remain open.

### Fetch through installed imports

The combined replay proposes one layout with the provider shifted by the
client's highest load segment end rounded up to 4 KiB, including zero fill.
Lean checks that all segments fit without overlap or 64-bit wraparound.
If the proposal would overflow, the installation result is still available
and the sweep omits `function_relocations.code_fetch`.

`Solver.Certificate.LinkedArray.fetched` loads both images over arbitrary
x86 memory and installs the listed function slots in any order. For each
slot it reads back the pointer and fetches through it in that same memory.
Every window in the declared extent agrees with the provider file bytes.
For an unsized symbol this covers only the entry byte. The report records
the bias and counts slots separately from `LinkedBinaryClosed`.

This ideal load does not establish runtime placement, address translation,
other loader writes, call reachability or execution of the fetched bytes.

### Memory outside function import slots

For a checked placement, `Solver.Certificate.LinkedArray.memoryPreserved`
covers any sequence of eight-byte writes at the listed function slots.
The sequence may omit slots, repeat a slot or write arbitrary values.
Every provider segment and every client byte outside the listed slots
retain the loaded contents, including zero-filled tails. Addresses outside
both images retain their prior values.

The sweep reports one checked layout under
`function_relocations.memory_preservation` when the placement fits. The
count leaves `LinkedBinaryClosed` unchanged. The proof does not cover
writes to other locations or establish which writes a runtime loader makes.

### Dispatch and imports in one memory

On the [measured build](#measured-build), the replay placed musl at a bias
of 4,276,224 bytes. `Solver.Certificate.LinkedArray.jointFetch` checks all
eight dispatch slots in the same memory used to fetch through the 119
installed imports. For any prior memory and any order of the listed writes,
each index still selects its original function. Every byte window inside
that function agrees with the BusyBox executable. The theorem leaves the
choice of index and the execution of the selected function open.

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Dispatch slots sharing the checked layout and writes with provider fetches | 8 | 8 | 8 | 8 |

The sweep reports `dispatch_table.installed_fetch` only when the proposed
layout fits. It counts repeated slots separately and leaves
`LinkedBinaryClosed` unchanged.

The nested `dispatch_table.installed_fetch.decode` result records
`Solver.Certificate.LinkedArray.jointDecode`. For any window within a
dispatch target or imported function, the exact x86-64 decoder returns
the same instruction and length, or the same failure, on the installed
bytes and the corresponding file slice. An unsized import still exposes
only its entry byte. Splitting the slice into proposed instructions also
gives the memory binding required by `Solver.Binary.step_iff`. The caller
must still establish a successful graph lift. This result adds no count
of decoded instructions or executed calls.

### Partially installed imports

`Solver.Certificate.LinkedArray.partialFetch` covers every point between
the listed writes, including the initial and final stores, in any order.
At each point the eight dispatch slots and the imports already installed
fetch the corresponding file bytes in the same memory. Each pending slot
still reads the eight-byte word it held before installation. That word
need not be a valid function pointer.

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Function slots at every installation boundary | 119 | 119 | 119 | 119 |

`function_relocations.partial_fetch` counts each slot once across all
orders and boundaries. Like the complete fetch proof, it requires a
checked placement of both images. The result assumes the listed writes
with no intervening changes. Runtime binding and execution remain open.

### Linked ELF

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Writes confined to stack pushes through return | 321 | 14 | 14 | 14 |
| Writes confined below entry RSP through return | 321 | 14 | 14 | 14 |
| Writes confined below entry RSP up to syscall | 321 | 0 | 0 | 0 |
| Constant return register | 321 | 2 | 2 | 2 |
| Fixed direct tail destination | 321 | 11 | 11 | 11 |
| Constant syscall number at entry | 321 | 0 | 0 | 0 |
| Direction flag discipline | 321 | 168 | 168 | 168 |
| Local control flow | 321 | 162 | 162 | 162 |

`asm --linked` reported **LinkedBinaryClosed = 24** distinct entry
addresses across the first six overlapping rows. All 24 entries have at
least one SSA pairing. Eleven of the 14 push-only proofs exclude all writes.
The stack window checks bound writes below the entry stack pointer and
include three direct callers. The last two rows independently count sized
function ranges. The generic `Solver.Binary` replay checks the ELF load map,
symbol extent and instruction bytes in Lean. The direction property starts
with DF clear. Local control
flow checks instruction successors within the range and allowed exits.
Neither range count contributes to the entry union.

Closure is relative to each row. No row establishes compiler equivalence,
all dynamic relocations, musl contract discharge, Linux syscall handling
and return, memory translation, interrupts, or a hardware output trace.

## Full write and exit request

Run the replay with the sweep's printed directory in `report`, the installed
musl 1.2.5 shared object in `libc` and the unstripped Linux 7.4 image in
`vmlinux`. The measured installation has the same digest as the build's
`lib/libc.so`. This command requires GNU objdump and a host that permits
`strace -i`. It uses the existing artifacts without rebuilding them.

```sh
python3 usecases/busybox/scripts/console.py \
  --image "$targets/busybox/build/busybox" --libc "$libc" \
  --ir "$report/ir" --vmlinux "$vmlinux" --work-dir "$targets"
```

The printed directory contains the original host trace, the generated
`Console.lean` proof, the embedded kernel image and `console.json` with
digests, proposed instruction boundaries, measurements and open premises.
The host observed a 12-byte write to fd 1, `exit_group(0)` and status zero.
The two resume addresses give a common proposed load bias. This run used the
BusyBox and musl digests in [Measured build](#measured-build) and Linux
7.4.0+ vmlinux SHA-256
`b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b`.

| Property | Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty |
| --- | ---: | ---: | ---: | ---: |
| Full polled output, caller-visible completion and zero-status exit request | 1 | 1 | 1 | 0 |

The generated theorem applies `Solver.EndToEnd.LinkedWrite.linked` once.
Lean checks the following facts for this invocation.

- Slot 2 loads `echo_main` after installing the `write` import. That slot
  and the biased address of musl's `write` are read in the same store.
  This replay installs only that relocation.
- The move sequence ending in `SYSCALL` in `__syscall_cp_asm` passes the
  number, descriptor, address and length from RSI, RDX, RCX and R8.
  The second fragment in `_Exit` requests syscall 231 and retains RDI.
  Both sequences match bytes in the provider's executable mapping.
- The kernel copy site lies in `_copy_from_user`. Its loaded REP MOVSB
  and relative exception entry match the user-copy pack.
- Joining the two command arguments with a space and appending a newline
  yields the captured stdout. For the proposed twelve ready samples,
  the 8250 port observation is exactly `hello world\n`. The replay uses
  the synchronous data and status ports from `serial-ready.toml` and its
  reset status 0x20 as both the ready mask and the proposed sample value.

The machine result assumes the application reaches the installed function
with that buffer and the library forwards its arguments. A successful
read fixes the count and proves that every source byte resolves. Every
byte which a translated user step adds to the virtual store is also
written to physical RAM through the user view, and a store into a
write-protected frame has no successor. Bytes stored before the stub are
therefore the bytes the copy reads. Lean checks the return address against the captured
write PC and verifies its canonicality. The translated entry
block, physical copy, synchronous device execution and SYSRET share RAM at
their boundaries.

Lean also replays the register save and restore in `entry_SYSCALL_64`.
The 21 pushes build the frame and the exit pops it, switches to the second
stack and reloads the user's RSI, RDI and RSP. Their bytes, the two GS
exchanges and the padding before SYSRETQ match the loaded kernel image.
Every register except RAX therefore has its value from the trap. The
generated proof also exhibits a quiet kernel state for the handler premise.

Lean then replays the decoded fast path between the save and the test:
`do_syscall_64`, the compare tree in `x64_sys_call`, `__x64_sys_write`, and
the exit work back to the test instruction, including
`arch_exit_to_user_mode_prepare` and its alternative-instruction stub. It
checks that the service receives the caller's three arguments, that the
returned count is stored in the saved RAX slot, that the other saved slots and
the callee-saved registers survive the exit work, and that the success byte is
nonzero. On this path the kernel does not read the saved original RAX: the
number arrives in RSI. The stub lies in a second loadable segment, which the
ELF file does not mark executable; the certificate binds its bytes with the
file's own permission bits.

Only the write service is not executed. It is assumed to return under the
calling convention with the copy count. The task words read on this path are
assumed quiet, bit 6 of the CPU feature byte tested by the exit work clear,
the saved trap flag clear and the return address in user range. STI, CLI and
the GS exchanges only advance the instruction pointer or stay outside the
model. The replayed bytes are the linked ones, before the booted kernel
patches its alternative sites, so a running kernel may execute different
instructions at those sites. Under those premises the caller reads all 12
bytes and receives 12 in RAX.

Lean replays `echo_main`'s comparison of that count with the request, from the
instruction `full_write` returns to up to the call to `free`. From any live CPU
there whose RAX equals R15, the seven fetched instructions take the equal
branch and leave status zero in RBP. The continuation premise therefore no
longer states the status. It still assumes a return path from `SYSRETQ` to that
instruction which preserves RAX and R15, and a cleanup and exit path which
carries RBP into RDI at the exit stub. Under those premises the next trap
carries status zero. Runtime loading, the intervening control paths, the application code which
fills the buffer, actual device readiness, physical delivery and process
termination remain open. The host trace supplies no evidence of UART traffic.

The replay also rejects these changes: a different observed payload byte, a
count stored beside the saved result slot, a false success byte, a restore
which reloads the wrong register, exit work which overwrites the saved-frame
pointer, and an exit stub which loads the status register. It rejects three
changes to the caller's comparison: an inverted branch, a different compared
register and an inverted condition for the status byte. The first is a
comparison with the expected bytes, not a proof of how the buffer is filled.

The handler premise of the certificate names existential kernel states. Once one quiet state exists,
`FullWrite.Handled` is equivalent to assuming the register file at SYSRETQ
(`FullWrite.Handled.iff_ready`). The replay shows that this register file is
what the decoded fast path computes under the service contract above. It does
not show that a kernel execution takes that path.

The write service cannot be discharged by replaying one straight path to the
port. In this kernel the terminal driver's `uart_write` queues bytes in a FIFO,
and the serial driver sends them from there, normally from its interrupt handler.
The terminal layer may also rewrite output, for example a newline into a
carriage return and newline. The port observation above is therefore that of
the certificate's synchronous output model applied to the write buffer, not of
this kernel's console path.

The client side has a limit of its own. This build has no applet which
writes to standard output without first calling `xmalloc`: `echo` allocates
even without arguments, so the buffer contents remain a premise.
