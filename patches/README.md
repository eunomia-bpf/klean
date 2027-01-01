# Verified Bug-Fix Patches (`patches/`)

This directory tracks **confirmed real bugs** discovered by `Leancc` (formerly `klean`) in unmodified upstream C codebases (Linux kernel, user-space C libraries, JIT runtimes) together with clean, upstream-ready fixes—without ever mutating the read-only upstream checkout.

## Directory Convention

```text
patches/
├── README.md                              # Index of confirmed findings and upstream status
└── <target>/                              # e.g. linux/, ubpf/, posix-lib/
    └── <NNN>-<short-slug>.patch           # Standard unified diff (`git format-patch` style)
```

## Entry Requirements (Zero Noise)

Every patch added under `patches/` MUST include in its patch header / index entry:
1. **Pinned upstream commit & target file/function** (exact commit SHA and `.config` / build flags).
2. **Reproducible pre-patch finding**: the exact `klean-extract` + `klean-solve` command and failing property class (e.g., resource leak, `sleep-in-atomic`, AB-BA lock order, missing `IS_ERR` check, uninitialized stack leak, UB trap, UAF).
3. **Post-patch verification**: applying the patch ephemerally in `/tmp` passes both the previously failing `klean-solve` check and relational non-regression (`old.ll` vs `new.ll`), with zero hand-written `.lean` files committed under `patches/`.

## Index

| ID | Target | Pinned Commit | Property Class | Summary | Upstream Status |
| --- | --- | --- | --- | --- | --- |
| *(none yet)* | — | — | — | Confirmed whole-kernel and C findings will be recorded here as `solver/` closes open gaps | — |

## Linux sweep status

The declarative [whole-build sweep](../usecases/linux/packs/README.md) records
local solver diagnostics separately from confirmed source defects. The paired
`misc_seq_start` / `misc_seq_stop` mutex transfer is an explicit callback
interface, replayed with boundary contracts; its empty-boundary diagnostics
do not justify a Linux patch. See the [subsystem report](../usecases/linux/SUBSYSTEM_REPORT.md)
for measured coverage and remaining precision gaps. No patch is added for an
unconfirmed finding.
