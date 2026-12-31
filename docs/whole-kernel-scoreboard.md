# Whole-Kernel Scoreboard (`klean` Flow)

Reproducible snapshot of the `.config`-agnostic LLVM IR extraction and Flow
certificate verification on a live QEMU-booted minimal Linux 7.4.0+ (`x86_64`,
`LLVM=1`/Clang 19.1.7) build.

## Kernel

| Field | Value |
|---|---|
| Source tree | mainline `7.4.0+` (`f69035c81d74357401522b7e4275fa6d7f482a85`) |
| Config | `build-minimal` (CONFIG_BPF=y, BPF JIT, SMP) |
| QEMU boot | `KLEAN_LINUX_BOOT_OK 7.4.0+ x86_64` (`qemu-boot.log`) |
| Compilation records | 818 (773 C and 45 standalone assembly) |
| Compiled C functions | 16979 |
| Extracted functions (LLVM IR SSA) | 16979 (**100.0%**) |
| Unknown IR ops | 0 |
| Inline asm sites | 22069 |
| IR operations | 826857 |
| Config SHA-256 | `55270e65c591b8f013435708716d5629223a4e97619eab11c448e72c4df92edc` |
| Atomic ops | 0 |

## Historical Flow results (lock / RCU / sleep-in-atomic / refcount)

| Projection | CFGs | Accepted | Kernel-checked (`by decide`) | Suspects |
|---|---|---|---|---|
| spinlock / mutex / rwsem / RCU (+ sleep-in-atomic, refcount) | 2426 | 2058 | 1866 | 368 |

- 19 certificate shards (`Shard0..Shard18.lean`, 100 CFGs each, ephemeral) all
  verified by `lean`: rc=0, 0 errors (156 s total).
- Suspects: 279 `release-unheld`, 79 `leak`, 10 `state-conflict` — dominated
  by functions whose lock acquisition is conditional or asm-wrapped (e.g.
  `intel_put_event_constraints` has an early return before the lock and frees
  the lock on an alternate path) and helpers releasing a caller-held lock.
  No genuine kernel defect was confirmed in this pass.

## RIP-relative LEA replay

The same 22,069 inline assembly sites were replayed with and without the
64-bit RIP-relative `lea` rule. The site stream has SHA-256
`1002fef04e1e2e36631e78f454aee0a9d973198ab475baa0a3d1109d9278c00e`.
Absolute source paths contribute to this digest.

| Replay | Empty memory clobbers | x86lean | LNSym | PrivAsmTCB | Canonical certificates | Functions with all sites discharged |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Before (`7bb8bae`) | 4427 | 11365 | 0 | 6277 | 87 | 2970 |
| With RIP-relative LEA | 4427 | 11387 | 0 | 6255 | 88 | 2976 |

**15,814 / 22,069 sites (71.66%)** discharged. Of 5,457 functions with
inline assembly, 2,481 still have at least one residual site. See the
[subsystem totals](../usecases/linux/SUBSYSTEM_REPORT.md#inline-assembly-coverage).
Functions without sites are excluded from both function counts.

All 22 newly discharged sites use the canonical encoding `48 8d 0d 00 00 00 00`.
`ripLea` proves the complete sequential state update for every live input,
destination register and sign-extended displacement. The instruction writes
the following PC plus the displacement and advances RIP by the instruction
length. Symbolic relocations and multi-instruction templates remain open.
The proof assumes the post-decode instruction and canonical allocation.
It does not establish whole-function correctness or transitive closure.

### Reproduce the assembly comparison

Use the existing build and an external scratch directory. Run extraction once
and save the first mapping with the baseline solver. After updating and
rebuilding, replay the same input with the comparison flag.

```sh
export LAKE_JOBS=2
BUILD=/path/to/build-minimal
LOCK=/path/to/shared/build.lock
WORK=$(mktemp -d)
flock "$LOCK" lake build Solver EnvSpec Extractor Klean klean-extract klean-solve klean
.lake/build/bin/klean-extract llvm --build-dir "$BUILD" --work-dir "$WORK/ir" \
  --jobs 1 --pack tests/extractor/preempt.toml --json "$WORK/extract.json" \
  --asm-jsonl "$WORK/sites.jsonl"
flock "$LOCK" .lake/build/bin/klean-solve asm "$WORK/sites.jsonl" \
  --json "$WORK/before.json" --mapping "$WORK/before.jsonl"
# After updating to the revision with RIP-relative LEA
flock "$LOCK" lake build Solver EnvSpec Extractor Klean klean-extract klean-solve klean
flock "$LOCK" lake env lean .klean/AxiomCheck.lean
flock "$LOCK" .lake/build/bin/klean-solve asm "$WORK/sites.jsonl" \
  --json "$WORK/after.json" --mapping "$WORK/after.jsonl" \
  --previous-mapping "$WORK/before.jsonl"
```

The comparison checks each ordered site digest and requires every prior
discharge to retain its category. It rejects a changed population and any
regression, even if another site improves. Instruction numbers may change.
The JSON field `residual_comparison` reports 22 removals. This comparison
is an accounting check over the two mappings. Lean and AxiomGate check the
canonical instruction certificates separately.
