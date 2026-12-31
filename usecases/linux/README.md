# Linux 7.4+ verification

Boot the pinned x86-64 kernel in QEMU, extract LLVM SSA from the C files in
its compilation database, and check resource balance and sleep ordering. The Linux
source, build, initramfs and generated IR stay outside this repository.

## Quick regression test

From the repository root on x86-64 Linux with Python 3.11+, GNU coreutils,
Clang and readelf, run

```sh
python3 -B usecases/linux/ci/smoke.py
```

The [composite action](ci/action.yml) runs the same smoke test. Its small
C inputs include both passing and deliberately broken cases.

| Fixture | What the smoke test checks |
| --- | --- |
| Module | ELF init and exit sections, registration and cleanup of the same device |
| Livepatch | Matching LLVM signatures and canonical bodies, then a changed constant |
| BPF kfunc | The release call receives the SSA result of the acquire call |
| Cross-configuration | Lock traces, per-CPU pointer use, BPF ID removal, iteration and map FD lookup, including mismatched RT headers, IRQ flags, map operands and reversed branches |

The module fixture is an unlinked relocatable object. These tests exercise
extraction without loading a module, applying a patch or running a BPF program.
They also dry-run the sequential build recipe, reject stale configuration
headers, and test double release and sleep inside an RCU read section.

After `lake build`, add `--lean` for the lock proofs, BPF ID graphs and two
generated Flow certificates. To use the composite action in a GitHub Actions job after
checkout and build, add the following step. Omit `with` for the fast test
without Lean. Neither mode fetches Linux or needs QEMU.

```yaml
- uses: ./usecases/linux/ci
  with:
    lean: "true"
```

## Verify an existing build

Use a clean checkout of [the pinned revision](linux-pin.json), an out-of-tree
`LLVM=1` build and a static x86-64 BusyBox initramfs. Install Git and
`qemu-system-x86_64` and put the build's Clang on `PATH`. Only use a trusted
build directory because the extractor executes its compilation commands.

```sh
usecases/linux/scripts/fetch-and-verify.sh \
  --linux-src "$LINUX" --build-dir "$BUILD" --initrd "$INITRD" \
  --jobs 2 > /tmp/linux-summary.json
```

The script checks the Git revision, the build's `source` link and kernel
release. Before boot it compares `.config` with the definitions in
`include/generated/autoconf.h` that Clang sees. Rebuild and regenerate the
database after changing configuration. The header check alone cannot
establish which configuration produced an existing image.

QEMU boots `arch/x86/boot/bzImage` with TCG and runs BusyBox `uname -rm`
through `rdinit=/bin/sh`. The serial console must report
`KLEAN_LINUX_BOOT_OK 7.4.0+ x86_64` and the guest must exit without a panic
within 60 seconds. The default initramfs is `$BUILD/../initramfs.cpio.gz`.

The build must contain `.config` and the `compile_commands.json` named in
[klean.toml](klean.toml). To generate the database in a writable build, run

```sh
python3 "$LINUX/scripts/clang-tools/gen_compile_commands.py" \
  -d "$BUILD" -o "$BUILD/compile_commands.json"
```

## Start from scratch

On a machine without a Linux checkout, install the kernel build dependencies
(including Make, Clang/LLVM, LLD, bc, flex, bison, libelf and OpenSSL headers).
To create a new initramfs with `busybox-static`, GNU cpio and gzip, run

```sh
export INITRD="$HOME/initramfs.cpio.gz"
root=$(mktemp -d)
mkdir "$root/bin"
cp "$(command -v busybox)" "$root/bin/busybox"
ln -s busybox "$root/bin/sh"
(cd "$root" && find . -print0 | cpio --null -o -H newc) | gzip > "$INITRD"
rm -r "$root"

usecases/linux/scripts/fetch-and-verify.sh \
  --fetch "$HOME/linux-check" --profile minimal-boot --initrd "$INITRD"
```

`--fetch` requires a new directory outside Klean. It shallow-fetches the full
commit into `linux/`, builds in `build/`, generates the database and runs the
same verification. Reuse these paths with `--linux-src` and `--build-dir`.

## Compare configurations

All profiles start with `make ARCH=x86 LLVM=1 tinyconfig`. The script merges
the original [boot fragment](configs/minimal-boot.fragment), then the selected
overlays, and runs `olddefconfig` before building `bzImage`.

| Profile | Requested features |
| --- | --- |
| `minimal-boot` (default) | SMP, serial console, gzip initramfs, BPF syscall and seccomp |
| `bpf-seccomp-net` | Networking, TCP/IP, packet sockets, netfilter and seccomp filters |
| `fs-mm-debug` | Block devices, ext4, debugfs, VM and list checks |
| `smp` | SMP with an eight-CPU limit |
| `up` | SMP disabled, debug spinlocks to preserve out-of-line lock calls |
| `preempt-rt` | Expert options and real-time preemption |
| `no-bpf` | BPF syscall and BPF disabled |
| `up-preempt-rt` | UP with debug spinlocks and real-time preemption |
| `up-no-bpf` | UP without BPF |
| `preempt-rt-no-bpf` | SMP with real-time preemption and no BPF |
| `up-preempt-rt-no-bpf` | UP with real-time preemption and no BPF |

The last four profiles combine existing fragments in the order listed in
[linux-pin.json](linux-pin.json). Together with `minimal-boot`, `up`,
`preempt-rt` and `no-bpf`, they cover all eight combinations of
`CONFIG_PREEMPT_RT`, `CONFIG_SMP` and `CONFIG_BPF_SYSCALL`. The network,
filesystem and eight-CPU profiles provide three more samples of the
non-RT SMP case with BPF syscalls enabled.

### Compare the shared files without rebuilding

With an existing minimal build, its `scripts/kconfig/conf` executable and
the LLVM build tools on `PATH`, run the following after `lake build`.

```sh
python3 -B usecases/linux/scripts/compare.py \
  --linux-src "$LINUX" --build-dir "$BUILD" --jobs 2 --lean > /tmp/linux-sample.jsonl
```

For each profile the script resolves Kconfig in temporary storage and
derives `generated/bounds.h` from Clang's assembly output for
`kernel/bounds.c`. This matters because both the CPU limit and the spinlock
layout can change. The scratch include directory takes precedence for
`autoconf.h` and `bounds.h`. Other generated headers and compiler flags
stay fixed. The comparison covers six shared files in seccomp, process
creation, filesystems and memory management. It also includes BPF core and
syscall code when enabled. With BPF disabled the delta counts functions
in the two omitted files as removed. Newly selected files are outside the sample.
The replay builds no kernel images.

Each `fixed-sample` JSON line lists the sources, Clang version, original
`build_config_sha256` and resolved `config_sha256`. The baseline for
`options_vs_minimal` and `functions_vs_minimal` is the first resolved
profile. The former compares assigned Kconfig values. The latter matches
functions by file and name and counts additions, removals and changes to
the extractor's canonical IR hashes. A changed hash alone says nothing
about behavioral equivalence.

### Matrix coverage and BPF invariance

Each report records ten resolved Kconfig values in `selectors`. A temporary
header checks those macros after Kbuild's forced includes for every sampled
C file, the bounds calculation and the lock probes. This catches a stale
include path even when two profiles produce identical lock traces.

The [profile list](cross_config/Profiles.lean) distinguishes all eleven
samples. In addition to the three mode flags, it checks BPF support,
networking, seccomp filters, ext4, VM debugging, debug spinlocks and the CPU
limit. In particular, the minimal profile has two CPUs and no seccomp
filters. The network profile enables the filters, the filesystem profile
enables ext4 and VM debugging, and the `smp` profile has eight CPUs.

The comparison reads `locks.preempt_rt`, `locks.smp` and
`locks.bpf_syscall` from resolved settings. After processing all profiles,
it rejects missing combinations and differences in lock traces or findings
at fixed RT and SMP settings. Repeating a profile cannot fill a missing
combination. Check the exit status even if every JSON line is present.

With `--lean`, both the lock and BPF ID replays prove `extracted_profiles`.
This equates the ordered list of names, selectors and observations to the
expected list, including the baseline used for deltas. Replacing the network
sample with a second minimal sample fails even if the name is changed.
The proof covers the selected settings and assumes the Kconfig and LLVM
extraction. It does not compare every macro or prove header provenance.

For locks, `extracted_matrix` proves that a row occurs in the extracted
list exactly when its evidence equals the expected Flow results for its RT
and SMP settings. This checks every row, including repeated settings.
`bpf_invariant` then gives a common set of lock observations with BPF
syscalls enabled and disabled for each RT and SMP pair. The claim covers
the projected probes in this sample. Other options can change alongside
these switches, and the proof assumes the configuration and LLVM extraction.

### Lock invariance across profiles

[The probes](cross_config/locks.c) compile against the pinned kernel headers
with each resolved configuration. The fast test substitutes declarations and a small x86 IRQ fixture.
[The rules](cross_config/locks.toml) identify the raw and ordinary locks by
parameter, even when both use `_raw_spin_lock`. On RT, acquiring the ordinary
lock calls `rt_spin_lock` and may block. The extractor inserts a sleep event
**before** that acquisition. It recognizes x86 `cli` and `sti` as the boundaries
of the IRQ-disabled interval. Unexpected calls, extra blocks or missing probes
fail the replay.

| Probe | Non-RT | RT |
| --- | --- | --- |
| Acquire an ordinary lock, then a raw lock | Pass | Pass |
| Acquire a raw lock, then an ordinary lock | Pass | Reject |
| Disable IRQs, then acquire an ordinary lock | Pass | Reject |
| Call `schedule()` under a raw lock | Reject | Reject |
| Require masked IRQs under `raw_spin_lock_irqsave` | Pass | Pass |
| Require masked IRQs under `spin_lock_irqsave` | Pass | Reject |
| Acquire an ordinary lock, then use `raw_spin_lock_irqsave` for the guarded call | Pass | Pass |
| Acquire an ordinary lock inside `raw_spin_lock_irqsave` | Pass | Reject |
| Nest raw `irqsave` inside ordinary `irqsave` and check IRQs before and after the inner restore | Pass | Reject after restore |
| Disable IRQs, take and restore a raw lock, check IRQs, then enable IRQs before sleeping | Pass | Pass |
| Disable IRQs, take and restore a raw lock, then acquire an ordinary lock before enabling IRQs | Pass | Reject |
| Require masked IRQs under `raw_spin_lock_irq` | Pass | Pass |
| Require masked IRQs under `spin_lock_irq` | Pass | Reject |

The table assumes hard IRQs enabled at entry. On non-RT, both `irqsave` forms
mask them. On RT, only the raw form does. The ordinary form lowers to
`rt_spin_lock` and `rt_spin_unlock`. The pair alone passes, but it cannot
establish the precondition of `requires_irqs_disabled()`, a nonblocking
test call. Flow checks that precondition by consuming and immediately
returning the IRQ token. Where the compiler emits a save and restore,
the extractor pairs each restore with the most recent outstanding save,
checking both the lock and the saved SSA value.

Each `acq:irq` in the trace opens a masked interval. Nested saves preserve
the mask. Lean projects only the outermost interval onto Flow's IRQ token
and checks the guard at each call site. In `spin_irqsave_then_raw_irqsave`,
the first guard passes in both layouts. After the raw restore, the ordinary
lock still masks IRQs only on non-RT. With an explicit `local_irq_disable()`
instead, the raw restore leaves IRQs masked in both layouts. On RT,
`spin_after_raw_irqrestore` therefore reports a sleep conflict with `irq`
even though the raw lock has been released.

Each report includes `bounds` and `locks`. Under `locks`, `missing_required`
records the unsatisfied IRQ guard separately from `sleep_in_atomic`.
On RT, `raw_irqsave_then_spin` reports both `raw` and `irq` at the potentially
blocking acquisition. With `--lean`, the script checks all 143 named traces,
atomic kinds and findings against [the proofs](cross_config/Invariance.lean)
after writing the JSON lines. Check the command's exit status. Without
`--lean`, the comparison checks the extracted rows without proof replay.

The proofs check each atomic kind separately using `Klean.Flow`. For enabled
entry, certificates imply exclusion safety and empty exit state. For a forbidden
order, a failing replay rules out **every** certificate. This table covers the
thirteen straight-line probes with one lock per kind and up to two nested
IRQ intervals. The C compiler, IR extraction and mapping from calls to actions
are trusted. The separate `flow` counts for
the sampled kernel files use the general scanner, which does not recognize
`rt_spin_lock`. A lower RT count can reflect that difference in coverage.

### Callers that already masked hard IRQs

The script replays four of the same traces with the caller's IRQ token held.
Each `locks.masked_entry` record reports `exit_masked` and `sleep_in_atomic`
separately. All four guarded calls find IRQs masked in this replay.

| Lock pair around the guard | Non-RT | RT |
| --- | --- | --- |
| Raw `irqsave` and `irqrestore` | Preserves mask | Preserves mask |
| Ordinary `irqsave` and `irqrestore` | Preserves mask | Preserves mask, may block |
| Raw `_irq` | Enables IRQs on return | Enables IRQs on return |
| Ordinary `_irq` | Enables IRQs on return | Preserves mask, may block |

For a raw `_irq` pair, `mask:irq` sets the mask even when already set and
`enable:irq` clears it unconditionally. The ordinary pair does the same on
non-RT. On RT both ordinary pairs leave the mask untouched, so the caller's
mask excludes their potentially blocking acquisition. Lean checks the 44
additional entry cases and proves exactly when a `checkInvH` certificate
can preserve that token without a sleep conflict. This requires a raw
`irqsave` pair on RT. Either `irqsave` pair works on non-RT.

### Conditional acquisition and IRQ restoration

Two more probes use `raw_spin_trylock_irqsave` and `spin_trylock_irqsave`.
Each calls `requires_irqs_disabled()` and unlocks only on success.
The [extractor](cross_config/trylock.py) checks the attempt's return value,
the branch destinations, the lock operand and the flags passed to the
unlock. For the five-block x86 layout it also checks the flags read before
`cli`, the test of bit 9 (IF) on failure and the branch to `sti`.

| Attempt | Success | Failure |
| --- | --- | --- |
| Raw on either configuration, ordinary on non-RT | Guard passes, unlock restores the saved mask | Execute `sti` only if the caller had IRQs enabled |
| Ordinary on RT | Guard passes only if the caller already masked IRQs | Return directly without touching IRQs |

`locks.trylock` reports four rows per probe covering both entry masks and
both outcomes. Each row includes the basic block indices, projected trace,
return mask and any missing IRQ guard. Lean checks all 88 rows across eleven
profiles. It proves that the lock and mask effects alone preserve the entry
state on every path. With the guard included, only a successful ordinary RT
attempt with IRQs enabled on entry lacks a preserving Flow certificate.

These results assume nonblocking try operations, the unlock contracts and
the extracted x86 paths. They do not establish whether a caller may use an
RT lock in a given interrupt context. The check covers the pinned Clang
layouts and rejects other instruction or branch shapes.

### Per-CPU pointers across lock boundaries

Fourteen probes pass a pointer from `this_cpu_ptr(&probe_slot)` to a nonblocking
call that expects the current CPU's slot. On SMP, the
[extractor](cross_config/percpu.py) follows the x86 `%gs` read of
`this_cpu_off`, the addition of the slot base and the pointer cast through
to the call operand. On UP, the call receives `@probe_slot` directly.

| Lookup and use | SMP, non-RT | SMP, RT | UP, non-RT | UP, RT |
| --- | --- | --- | --- | --- |
| Both under one raw or ordinary lock | Pass | Pass | Pass | Pass |
| Look up under nested locks, release the inner raw lock, use under the outer ordinary lock | Pass | Pass | Pass | Pass |
| Release and reacquire the ordinary lock between lookup and use | Pin lost | Pin lost | Pass | Pass |
| Change locks in either direction with an unpinned gap | Pin lost | Pin lost | Pass | Pass |
| Disable migration across raw unlock and ordinary lock | Pass | Pass | Pass | Pass |
| Disable migration after raw unlock or enable it before ordinary lock | Pin lost | Pin lost | Pass | Pass |
| Take the raw lock before releasing the ordinary lock | Pass | Pass | Pass | Pass |
| Take the ordinary lock before releasing the raw lock, with or without migration disabled | Pass | May sleep under raw lock | Pass | May sleep under raw lock |
| Look up after releasing either lock and acquiring the ordinary lock | Pass | Pass | Pass | Pass |

`locks.smp` records the resolved mode. Each of the 154 `locks.percpu` rows
across the eleven profiles reports `pin_lost` and `sleep_in_atomic`
separately. Both lock kinds prevent migration while held. An ordinary RT
lock allows preemption and can block on acquisition. Lean tracks one pin
shared by locks and explicit migration control. On SMP, lookup exchanges
that token for a live pointer obligation and use returns the token.
Releasing the last source of pinning requires the token back. Reacquiring
it later cannot repair the gap.

Consider a pointer captured under a raw lock and used under an ordinary
lock. On SMP with RT, overlapping the locks preserves the pin but may
block under the raw lock. Simply dropping the raw lock first loses the
pin. `raw_to_spin_refresh` avoids both problems by looking up the slot
after acquiring the ordinary lock.

To keep the **original** pointer, `raw_to_spin_pinned` executes these
four calls between lookup and use.

```c
migrate_disable();
raw_spin_unlock(raw);
spin_lock(plain);
migrate_enable();
```

`raw_to_spin_portable` checks both lock orders and all six placements
of one matched migration pair between lookup and use, plus the case
without a pair. Only the order above admits a Flow certificate across
all SMP and RT settings. The C probes cover that order, a late disable,
an early enable and overlapping locks with migration disabled.

Only the probes compile with `-DMODULE` so that `linux/sched.h` exposes
the two migration calls instead of inlining scheduler code. The proof
assumes the LLVM projection and call contracts. Disabling migration
pins the task without disabling preemption or preventing reentrancy.
A lost pin means the pointer may cease to name the current CPU's slot.
The proof does not establish actual migration, protection of slot
contents, deadlock freedom or scheduler and unlock implementations.

### BPF ID operations across profiles

The same comparison reads the LLVM output for `kernel/bpf/syscall.c`. It
checks the map, program and link variants of `bpf_*_free_id` and
`bpf_*_get_curr_or_next`. The [rules](cross_config/idr.toml) pair each
ID registry with its lock. The [replay](cross_config/idr.py) checks the
global operands of the lock and registry calls. On non-RT it also checks
that each IRQ restore uses the saved SSA value. On RT it checks the
explicit bottom-half disable and enable calls around the corresponding
lock pairs.

Each `idr_graphs` entry records the control-flow edges and ordered lock,
access, unlock and return sites. The comparison requires these projections
to match the minimal profile wherever BPF syscalls are enabled. All four
profiles without BPF omit the file and report an empty object.

For a fixed RT and BPF syscall setting, the comparison also requires the
same ID evidence on UP and SMP. This includes the interrupt guards,
atomic conflict paths and map descriptor graph with its branch directions.
The smoke test exercises all seven functions, including the retry edges
in the three iterators.

With `--lean`, `LinuxIdr.Matrix` checks all eight combinations of the
three flags. Every enabled row must contain the six named helpers with
their specified lock variants and the descriptor lookup. Every disabled
row must have empty ID evidence. This distinguishes helpers even when
their lock graphs coincide. The `smp_invariant` theorem gives the same
checked evidence for UP and SMP at each RT and BPF setting. The result
concerns the projected operations below. The machine instructions can
differ between UP and SMP.

Each extracted helper graph must equal one of the three
[checked graphs](cross_config/Idr.lean). Each `idr_remove` and
`idr_get_next` consumes and immediately restores the lock token as a
precondition check. Only an actual RT acquisition introduces a potential
sleep. Starting with no locks held, Flow proves that every finite walk
from entry satisfies these checks and every return leaves the lock
released. This covers any number of iterator retries. On the pinned
sample, seven enabled profiles give 42 graphs with 47 edges per profile.

The same graphs are also checked with a raw lock held or IRQs masked
throughout the call. Both contexts forbid sleep. A separate token tracks
the ID lock so the caller's token cannot authorize an ID access.

| Caller context | Non-RT | RT |
| --- | --- | --- |
| No locks held, IRQs enabled | All six preserve the entry state | All six preserve the entry state |
| Raw lock held or IRQs masked | All six preserve the entry state | All six have a path to a potentially blocking acquisition |

`idr_atomic_conflicts` maps each affected helper to a sequence of block
indices starting at entry. With `--lean`, each reported path must violate
sleep exclusion and rule out every Flow certificate preserving the
caller's state. The RT iterators acquire the lock in block `[0]`.
Removal reaches it via `[0, 1]`, while the early return via `[0, 2]`
preserves the caller's state even on RT. An empty object means no
conflicts among the extracted helpers. Check `idr_graphs` for coverage.

The proof assumes the translation from LLVM to these events, including
the effects of the listed calls and inline assembly on the lock. It
covers lock use and sleep exclusion for the specified entry states.
It does not determine which callers use these states or check the
legality of bottom-half operations in each interrupt context. ID allocation,
object lifetime, atomic instruction semantics and termination are also
outside its scope. A compiler change that reorganizes blocks may require
a new graph proof.

### Hard IRQ and bottom-half guards in the BPF helpers

Lock ownership alone does not say which interrupt operations surround
an ID access. The separate `idr_guards` field records ordered pairs of
block index and event for each helper, including `bpf_map_get_fd_by_id`.
The four profiles without BPF syscalls report an empty object.

| Helper | Non-RT guard | RT guard |
| --- | --- | --- |
| Map and program ID removal | Hard IRQs masked | Neither |
| Link ID removal | Bottom halves disabled | Bottom halves disabled |
| All three ID iterators | Bottom halves disabled | Bottom halves disabled |
| Map descriptor lookup and reference attempt | Bottom halves disabled | Bottom halves disabled |

For example, both map and link removal use block 1 for the lock,
access and unlock. The map's `spin_lock_irqsave` becomes an ordinary
RT lock, so the RT interrupt projection contains only `access` in
that block. Link removal retains `acq:bh`, `access`, `rel:bh`. The
extractor checks the explicit RT pair's matching arguments, including
the pinned `SOFTIRQ_DISABLE_OFFSET` of 512, and the placement of each
call in the corresponding lock or unlock block.

With `--lean`, `GuardResult` matches each event list against the
lock graph and checks three contracts from an initially unguarded
state. The first requires balanced transitions on every return.
The other two additionally require the hard IRQ or bottom-half token
at every registry operation and at the map reference attempt. Flow
proves exactly which contracts hold over all finite entry walks,
including retries and both descriptor unlock layouts. A walk to the
first access rules out each unavailable guard.

These are separate API guarantees. The check makes no inference about
which interrupt handlers might actually run. A missing guard describes
what the helper alone cannot supply. It does not imply that the kernel
requires that guard at the site.

### Map lookup with different unlock sites

The same sample checks `bpf_map_get_fd_by_id` separately. Its
`map_fd_graph` has 10 blocks and 15 edges in each of the seven enabled
profiles. The field is `null` with BPF syscalls disabled. The two compiled
layouts have different control flow.

| Site | Non-RT blocks | RT blocks |
| --- | --- | --- |
| Lock and look up the map | 3 | 3 |
| Attempt to take a reference | 5 | 4 |
| Release the lock | 4 on a miss, 5 on a hit | 5 after the branches join |
| Create the descriptor, then clean up on error | 7, 8 | 7, 8 |

The extractor matches the map registry and lock, checks that the reference
attempt uses the lookup result and follows its result to the descriptor
call. Cleanup must use the same map operand as descriptor creation.
The sorted graph edges alone cannot distinguish a branch from its reverse.
The `branches` field preserves each test as `[block, true target, false target]`.
The extractor checks the comparison and the SSA value it tests.

| Test | Non-RT | RT |
| --- | --- | --- |
| Lookup returned null | `[3, 4, 5]` | `[3, 5, 4]` |
| Reference result is an error pointer | `[5, 6, 7]` | `[5, 6, 7]` |
| Descriptor is negative | `[7, 8, 9]` | `[7, 8, 9]` |

With `--lean`, each graph must match its own layout. Starting empty,
Flow checks the same contract on every finite walk through either graph.
Lookup and the reference attempt require the ID lock. The contract uses
sleep events for descriptor creation and cleanup to require both outside
the critical section, including on RT. Every return leaves the lock free.

For an atomic caller, Lean checks a conflict on each layout. On non-RT,
`[0, 1, 2, 3, 5]` passes sleep exclusion until block 7 creates the
descriptor. On RT, `[0, 1, 2]` passes until the lock acquisition in
block 3. These are paths in the projected graph.

### Map reference ownership

Lean checks the three branch directions and tracks the pending reference
attempt through the unlock. On RT the extractor checks both inputs to
the shared `phi`. The hit forwards the attempt result. The miss supplies
`ERR_PTR(-ENOENT)`. For this predecessor Lean uses the unsigned x86-64
comparison `2^64 - 2 > 2^64 - 4096` to follow only the error edge after
the unlock. The lock proof above still covers both outgoing edges.

Under the call contracts, an error result ends the attempt without a
reference. A non-error result gives the caller one map reference. A
negative descriptor requires cleanup in block 8. Success transfers the
reference to the descriptor. Flow checks that no attempt, lock or local
reference remains at any return in either layout. Lean also exhibits a
return with a live reference if either cleanup or transfer is omitted.

This proof assumes the LLVM projection and the effects of the reference,
descriptor and cleanup calls. It does not verify the callees, the concrete
reference count, descriptor lifetime or general branch feasibility.

### Build and boot each profile

For a fresh checkout, repeat `--profile` in a single `--fetch` invocation
to compare profiles in order. Use this in place of the single-profile
command above. On a shared host, set `BUILD_LOCK` to the common lock file.

```sh
flock "${BUILD_LOCK:-$HOME/build.lock}" usecases/linux/scripts/fetch-and-verify.sh \
  --fetch "$HOME/linux-check" --initrd "$INITRD" \
  --profile minimal-boot --profile smp --profile up --profile preempt-rt \
  --profile bpf-seccomp-net --profile fs-mm-debug --profile no-bpf \
  --profile up-preempt-rt --profile up-no-bpf --profile preempt-rt-no-bpf \
  --profile up-preempt-rt-no-bpf > /tmp/linux-profiles.jsonl
```

Each successful verification writes one JSON line before the next build.
Between profiles, the script runs `make mrproper` in the same new output
directory to clear the old configuration, image and compilation records.
Only the last build remains. A failure stops the sequence and preserves
the summaries already written. Existing builds are read-only and accept
at most one profile.

Kconfig resolves dependencies. In particular, the original fragment requests
`SECCOMP_FILTER` but only the network profile enables its `NET` prerequisite.
With an existing build, use `--profile` to check the requested settings
without rebuilding. For example, to check the networking overlay, run

```sh
usecases/linux/scripts/fetch-and-verify.sh \
  --linux-src "$LINUX" --build-dir "$BUILD" --initrd "$INITRD" \
  --profile bpf-seccomp-net > /tmp/linux-net.json
```

The check permits additional options and accounts for the `NET` dependency.
Omit `--profile` for custom builds. The summary then reports `profile: null`.
Compare `config_sha256` across runs. Only `reference_config: true` indicates
a byte-for-byte match with the pinned minimal configuration. Its compiler
probes recorded Clang/LLD 19.1.7, rustc 1.101.0 with LLVM 23.1.8 and
pahole 1.30. Different tool versions can change the digest.

## Interpret the summary

Diagnostics go to stderr and the JSON summary goes to stdout. The harness
replays the database in a fresh temporary directory, strips dependency output
flags, and passes the same IR to [kernel_extract.py](../../tools/kernel_extract.py)
and [kernel_flow.py](../../tools/kernel_flow.py). Set `TMPDIR` to select scratch
storage and `--jobs` to limit parallel emission (1–4). Temporary files are
removed after the run. Both commands report `jobs` and wall time in
`seconds.extract` (including LLVM emission) and `seconds.flow`. These
times exclude Kconfig, kernel builds and boot. Keep the tool versions,
job count and host load comparable when interpreting timings.

The reference database has 818 entries. The extractor skips 45 assembly files
and parses 773 C translation units with 16,979 functions. Missing units,
empty extraction and unsupported operations fail the run. Extraction coverage
measures parser support. Flow suspects need review and do not fail the run.
Compare `flow.suspects_by_verdict` to see how many findings of each kind
occurred in each configuration.
`certificate_candidates` counts proposed invariants. The full run does not
check them in Lean or establish kernel correctness.
