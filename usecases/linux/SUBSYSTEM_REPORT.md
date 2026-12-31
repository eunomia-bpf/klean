# Linux 7.4 Subsystem Verification Baseline (Generic Solver Only)

Per [DECISIONS.md](../../DECISIONS.md), this report measures **only** the zero-handwriting generic automatic pipeline (`extractor/llvm/extract.py` -> `solver/flow/solve.py` -> Lean kernel `checkInv`/`FlowScan`). Hand-copied CFG projections and manual per-function Lean proofs are prohibited and have been removed.

## Baseline Measurement

- Linux 7.4.0+ (`f69035c81d74357401522b7e4275fa6d7f482a85`), x86-64 Clang 19.1.7, Lean 4.35.0.
- 41 translation units across 6 core subsystems (`kernel/seccomp.c`, `kernel/futex/core.c`, `mm/slub.c`, `fs/proc`, `kernel/sched`, `kernel/locking`):
  - **1,357** extracted functions, **0** unknown IR operations.
  - **301** Flow graphs selected -> **198 / 301** automatically certified and replayed by Lean with **zero hand-written proofs**.

| Scope | TUs | Extracted | Flow graphs | Auto Lean Certified | Open (Solver Gaps) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `kernel/seccomp.c` | 1 | 8 | 1 | 1 | 0 |
| `kernel/futex/core.c` | 1 | 34 | 13 | 9 | 4 |
| `mm/slub.c` | 1 | 163 | 26 | 19 | 7 |
| `fs/proc` | 25 | 342 | 71 | 36 | 35 |
| `kernel/sched` | 4 | 672 | 150 | 104 | 46 |
| `kernel/locking` | 9 | 138 | 40 | 29 | 11 |
| **Total** | **41** | **1,357** | **301** | **198** | **103** |

## Generic Solver Gaps Driving Remaining 103 Graphs

Rather than hand-writing per-function Lean files, closing the remaining 103 graphs requires three general upgrades in `solver/`:

1. **Path-sensitive conditional edge transfer**: automatic branch polarity handling for `trylock`, `IS_ERR`, and non-null pointer return checks.
2. **Interprocedural bottom-up helper summary inference**: automatically deriving callee `(pre_held, post_delta, may_sleep, cond_effects)` from IR rather than manual helper tables.
3. **Multi-resource vector state in `Solver/Flow.lean`**: native simultaneous tracking of independent locks, IRQ state, RCU depth, and refcounts declared in `.toml` packs.
