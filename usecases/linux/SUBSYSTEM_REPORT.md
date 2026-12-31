# Linux subsystem verification

Lean checked **170 of 270** lock-bearing function graphs emitted by the
baseline analysis. Source review supplied the missing entry, exit or helper
effects for **13 more** of those functions. The two sets cover **183 of 270**
functions under their respective assumptions. The baseline tool is unchanged.

## Measurement

The run used Klean `28a47c0`, Linux 7.4.0+ at
`f69035c81d74357401522b7e4275fa6d7f482a85`, x86-64 Clang 19.1.7 and Lean
4.35.0. The minimal build had SMP, lazy preemption, futex PI and strict
seccomp enabled. Its `.config` SHA-256 was
`55270e65c591b8f013435708716d5629223a4e97619eab11c448e72c4df92edc`.

Each function definition counts once per translation unit (TU). The extractor
reported zero unknown operations across these 41 TUs from the 818-entry build.
This measures parser coverage only. The scheduler includes code compiled via
`build_policy.c` and `build_utility.c`.

| Scope | TUs | Extracted | Lock graphs | Python OK | Lean baseline | Added | Still open |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| kernel/seccomp.c | 1 | 8 | 1 | 1 | 1 | 0 | 0 |
| kernel/futex/core.c | 1 | 34 | 13 | 10 | 9 | 1 | 3 |
| mm/slub.c | 1 | 163 | 26 | 19 | 19 | 3 | 4 |
| fs/proc | 25 | 342 | 61 | 47 | 29 | 4 | 28 |
| kernel/sched | 4 | 672 | 130 | 90 | 84 | 2 | 44 |
| kernel/locking | 9 | 138 | 39 | 29 | 28 | 3 | 8 |
| **Total** | **41** | **1,357** | **270** | **196** | **170** | **13** | **87** |

The baseline recognizes direct calls in the spinlock, mutex, rwsem and RCU
families. It infers entry and exit obligations by kind. Of 196 Python successes,
26 lacked a single invariant per block. Lean replayed all 170 emitted
certificates. The other 74 graphs had 64 unheld releases, five apparent leaks
and five state conflicts. These are analysis diagnostics. The additional
proofs address ten unheld releases, two apparent leaks and one state conflict.

## Targeted properties

Each cell counts functions with a checked instance over functions containing
a matching operation. A dash means no matching operation. Columns overlap.
The [replay script](subsystems/replay.py) defines the exact sets.

| Scope | IRQ pairing | Blocking sites | mm references | i32 decrement |
| --- | ---: | ---: | ---: | ---: |
| seccomp | 1/1 | 1/1 | — | — |
| futex core | 0/3 | — | — | 0/4 |
| SLUB | 3/19 | — | — | 3/23 |
| procfs | 1/3 | 5/27 | 2/17 | 0/12 |
| scheduler | 1/64 | 2/19 | — | 0/21 |
| locking | 3/35 | 3/5 | — | 0/10 |
| **Total** | **9/125** | **11/52** | **2/17** | **3/70** |

* IRQ pairing covers direct raw spinlock IRQ and save/restore variants.
  The graph tracks a disable or saved-flags obligation separately from the lock.
* Blocking covers direct calls in `BLOCKING`, including user copies and waits.
  Including `mmput` adds ten procfs functions to this denominator. In
  `kernel/fork.c`, `mmput` calls `might_sleep` before decrementing `mm_users`.
  Selected indirect procfs release callbacks also carry a sleep effect.
  `strictBlock` allows only an mm reference across a sleep and rejects
  repeated acquisition of a kind. Flow checks spinlock and RCU exclusion.
* Reference coverage tracks ownership transferred by `get_task_mm` and
  consumed by `mmput`. The denominator includes either call. Inline atomic
  operations and other reference families are outside this count.
* Arithmetic counts functions containing `add i32 x, -1`. Each checked
  decrement assumes a positive input below 2^32. Both replacement helpers
  also have a checked increment.

## Source review and proof boundaries

[Core.lean](subsystems/Core.lean) contains thirteen graph certificates for
fifteen functions. Two semaphore helpers share one projection, as do
`barn_get_empty_sheaf` and `barn_replace_empty_sheaf`.
`checked_walk` applies Flow soundness to any finite walk starting at entry,
including retries. Exit claims apply only to normal returns.

| Source | Diagnosis and checked effect |
| --- | --- |
| kernel/seccomp.c, `seccomp_set_mode_strict` | In `do_seccomp`, the strict-mode exits pass through the common unlock. The two user copies occur outside that critical section. Two trap blocks have no return. This strengthens an existing certificate. |
| kernel/futex/core.c, `futex_q_lockptr_lock` | The apparent leak is a handoff. A changed pointer releases the old lock before retry. A normal return drops the RCU guard and keeps one spinlock. |
| mm/slub.c, `barn_get_empty_sheaf` | Only the successful trylock edge acquires the lock. Failure restores saved flags, including the already-disabled case. The decrement uses a second, locked check of `nr_empty`. The LLVM theorem assumes the value remains positive through list removal. |
| mm/slub.c, `barn_replace_empty_sheaf` and `barn_replace_full_sheaf` | Both follow the same trylock protocol. The latter has an extra early capacity rejection. Replay checks the locked test, field offsets and load/add/store operands. Given a positive source count and a combined count below 2^32 at the two loads, the LLVM adds preserve the sum without wrapping. The unlocked capacity check cannot establish that bound. |
| fs/proc/inode.c, `close_pdeo` | The source declares the unload lock held on entry and released on exit. The completion wait and callback run unlocked. Applying this summary to `proc_reg_release` and `proc_entry_rundown` accounts for the matching-file exit and the rundown loop's reacquisition. |
| fs/proc/array.c, `proc_pid_statm` | The non-null edge alone receives a reference. Replay checks that the same SSA value reaches `mmput`. The null path owns nothing. This function has no baseline lock graph. |
| fs/proc/array.c, `proc_pid_status` | The optional mm result survives the task lock section until the null test in block 23. Only the non-null path calls `mmput`, with the original SSA value. In `task_sig`, `lock_task_sighand` transfers the lock and saved flags only on success. The signal loop preserves both until the restore in block 35. |
| kernel/sched/wait.c, `do_wait_intr` and `do_wait_intr_irq` | The caller supplies the waitqueue lock. Both helpers drop it around `schedule` and return it held, including interrupted paths. The IRQ variant also enables IRQs while scheduling. |
| kernel/locking/semaphore.c, `__down`, `__down_timeout`, `__down_common` | The caller holds the semaphore spinlock with IRQs off. Each retry releases both obligations before `schedule_timeout` and restores both afterward. |

The conditional siglock contract follows `include/linux/sched/signal.h`
and `kernel/signal.c`. The helper drops the lock and restores flags before
retrying a changed sighand pointer. Replay checks the caller's flags slot.
For the three barn helpers it checks the saved interrupt bit test, the
conditional `sti` and the flags selected by the success-path phi.

The helper contracts carry assumed provenance. Replay compares graph edges,
ordered projected actions and the arithmetic instructions against freshly
extracted IR. The futex RCU guard and saved-flags effects use source-reviewed
annotations. The proofs do not establish pointer identity for locks, actual
flag values, memory updates, scheduling progress, helper implementations or
the absence of unrecognized blocking calls. Outstanding cases include nested
bucket locks in `__futex_pivot_hash`, the state conflict in `do_task_stat`
and runqueue transfers in `__schedule`.

## Reproduction

From the repository root, set `BUILD` and `SOURCE` to the existing minimal
build and source directories. Set `WORK` to a fresh scratch directory and
`LOCK` to the shared build lock. The script selects compilation database
entries, replaces dependency output with Clang's original working directory,
and invokes the two kernel tools. It processes one IR file at a time.

```bash
set -e
export LAKE_JOBS=2 LEAN_NUM_THREADS=2
flock "$LOCK" lake build
python3 usecases/linux/subsystems/replay.py "$WORK" --extract "$BUILD" "$SOURCE"
for shard in "$WORK"/*/certs/*.lean; do
  flock "$LOCK" lake env lean -DmaxHeartbeats=3000000 "$shard"
done
flock "$LOCK" lake env lean -R usecases/linux/subsystems -o "$WORK/Core.olean" \
  usecases/linux/subsystems/Core.lean
LEAN_PATH="$WORK" flock "$LOCK" lake env lean "$WORK/Replay.lean"
flock "$LOCK" lake env lean .klean/AxiomCheck.lean
```

Omit `--extract` and its arguments to reuse existing scratch IR and reports.
The standalone Core invocation includes AxiomGate for the subsystem theorems
and rejection tests for a wrong futex postcondition, sleeping with IRQs off,
a missing reference release, a locked `mmput` and a missing flags restore.
