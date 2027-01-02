# Pinned LLVM Toolchain

`toolchain/llvm-project` is an opt-in Git submodule pinning the dedicated
LLVM fork at:

- Repository: <https://github.com/eunomia-bpf/llvm-project.git>
- Branch: `main`
- Commit: `c241e3801682a3e6efbdb664dd446c6e369ebc62` (upstream `main` tip, 2027-01-02)

The submodule is registered with `shallow = true` and `update = none`, so
a normal checkout and the standard CI build never fetch it. Fetch it only
when compiling targets or building the extractor's `libLLVM` binding.

## Why one pinned LLVM

The same LLVM version must produce the code Leancc extracts and the code
it verifies:

- Target compilation: `clang` and `lld` build the Linux kernel, musl, and
  BusyBox targets whose LLVM SSA is extracted.
- SSA extraction: the extractor links `libLLVM` from the same source tree
  to read the LLVM SSA produced by that compiler.

Pinning both sides to one commit SHA guarantees they cannot drift apart:
a target built by one LLVM version is never extracted through a different
one. The pin tracks upstream `main` at the tip above, and all upstream
targets — LLVM `main`, torvalds/linux `master`, musl `master`, and
BusyBox `master` — are built from the latest upstream source, so compiler
defects discovered through extraction and verification are live upstream
defects rather than artifacts of a stale release snapshot. It also supports a zero trusted-computing-base design for lowering
hints — hints produced by this compiler are treated as untrusted
suggestions and re-checked against the Lean kernel proofs — and it makes
upstream LLVM compiler bugs reproducible and patchable against the exact
source that produced the artifact under verification.

The fork is licensed under Apache-2.0 with the LLVM Exception.

## Opt-in fetch

```bash
git submodule update --init --depth 1 --checkout toolchain/llvm-project
```

Verify the pin before building:

```bash
git ls-files --stage toolchain/llvm-project
# 160000 c241e3801682a3e6efbdb664dd446c6e369ebc62 0 toolchain/llvm-project
```

## Build

Configure a release build of `clang` and `lld` for `X86` and `AArch64`:

```bash
cmake -S toolchain/llvm-project/llvm -B toolchain/build/llvm \
  -G Ninja \
  -DCMAKE_BUILD_TYPE=Release \
  -DLLVM_ENABLE_PROJECTS=clang\;lld \
  -DLLVM_TARGETS_TO_BUILD=X86\;AArch64 \
  -DLLVM_ENABLE_BINDINGS=OFF
cmake --build toolchain/build/llvm
```

`toolchain/build/` is local build output only; it is not committed.

## Shared prebuilt cache

Where several checkouts share one machine, build once and reuse the
result keyed by the exact submodule SHA — for example, publish the build
under a cache directory named after the SHA:

```text
<cache-root>/c241e3801682a3e6efbdb664dd446c6e369ebc62/
```

A cache entry is valid only for its recorded SHA. Never reuse a build
produced from a different LLVM commit for extraction or target builds.
