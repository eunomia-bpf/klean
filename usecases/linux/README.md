# Linux 7.4+ verification

Boot the pinned x86-64 kernel in QEMU, extract LLVM SSA from the C files in
its compilation database, and check resource balance and sleep ordering. The Linux
source, build, initramfs and generated IR stay outside this repository.

## Quick regression test

From the repository root, with Python 3.11+, GNU coreutils and Clang, run

```sh
python3 -B usecases/linux/ci/smoke.py
```

This compiles a small atomic increment twice with different preprocessor
flags. Flow must accept the balanced paths and flag both an extra unlock
and a call to `schedule()` inside an RCU read section. The test also dry-runs
the three-profile build sequence, checks for a mismatched profile and a
stale C header, and verifies that changing the selected header changes the
extracted functions and Flow findings.
After `lake build`, add `--lean` to check the two generated certificates.
Neither test needs Linux or QEMU. A GitHub Actions job can run the fast test
after checkout with `- uses: ./usecases/linux/ci`.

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
the original [boot fragment](configs/minimal-boot.fragment), then an optional
overlay, and runs `olddefconfig` before building `bzImage`.

| Profile | Requested features |
| --- | --- |
| `minimal-boot` (default) | SMP, serial console, gzip initramfs, BPF syscall and seccomp |
| `bpf-seccomp-net` | Networking, TCP/IP, packet sockets, netfilter and seccomp filters |
| `fs-mm-debug` | Block devices, ext4, debugfs, VM and list checks |

### Compare the same eight files without rebuilding

With an existing minimal build, its `scripts/kconfig/conf` executable and
the LLVM build tools on `PATH`, run

```sh
python3 -B usecases/linux/scripts/compare.py \
  --linux-src "$LINUX" --build-dir "$BUILD" --jobs 2 > /tmp/linux-sample.jsonl
```

For each profile the script resolves Kconfig in temporary storage and puts
its generated `autoconf.h` first on Clang's include path. It replays the
same eight commands from the minimal database across BPF, seccomp, process
creation, filesystems and memory management. All other generated headers
and compiler flags stay fixed. This measures conditional compilation within
the sample. It omits newly selected files and does not build or boot images.

Each `fixed-sample` JSON line lists the sources, Clang version, original
`build_config_sha256` and resolved `config_sha256`. The baseline for
`options_vs_minimal` and `functions_vs_minimal` is the first resolved
profile. The former compares assigned Kconfig values. The latter matches
functions by file and name and counts additions, removals and changes to
the extractor's canonical IR hashes. A changed hash alone says nothing
about behavioral equivalence.

### Build and boot each profile

For a fresh checkout, repeat `--profile` in a single `--fetch` invocation
to compare profiles in order. Use this in place of the single-profile
command above. On a shared host, set `BUILD_LOCK` to the common lock file.

```sh
flock "${BUILD_LOCK:-$HOME/build.lock}" usecases/linux/scripts/fetch-and-verify.sh \
  --fetch "$HOME/linux-check" --initrd "$INITRD" \
  --profile minimal-boot --profile bpf-seccomp-net --profile fs-mm-debug \
  > /tmp/linux-profiles.jsonl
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
