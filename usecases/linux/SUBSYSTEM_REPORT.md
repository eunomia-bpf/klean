# Linux subsystem verification

Lean checked **198 of 301** function graphs emitted by the
baseline analysis. Source review supplied the missing entry, exit or helper
effects for **26 more** of those functions. The two sets cover **224 of 301**
functions under their respective assumptions. The baseline tool is unchanged.

## Measurement

The run used Klean tools at `82fe850`, Linux 7.4.0+ at
`f69035c81d74357401522b7e4275fa6d7f482a85`, x86-64 Clang 19.1.7 and Lean
4.35.0. The minimal build had SMP, lazy preemption, futex PI and strict
seccomp enabled. Its `.config` SHA-256 was
`55270e65c591b8f013435708716d5629223a4e97619eab11c448e72c4df92edc`.

Each function definition counts once per translation unit (TU). The extractor
reported zero unknown operations across these 41 TUs from the 818-entry build.
This measures parser coverage only. The scheduler includes code compiled via
`build_policy.c` and `build_utility.c`.

| Scope | TUs | Extracted | Flow graphs | Python OK | Lean baseline | Added | Still open |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| kernel/seccomp.c | 1 | 8 | 1 | 1 | 1 | 0 | 0 |
| kernel/futex/core.c | 1 | 34 | 13 | 10 | 9 | 1 | 3 |
| mm/slub.c | 1 | 163 | 26 | 19 | 19 | 3 | 4 |
| fs/proc | 25 | 342 | 71 | 57 | 36 | 17 | 18 |
| kernel/sched | 4 | 672 | 150 | 110 | 104 | 2 | 44 |
| kernel/locking | 9 | 138 | 40 | 30 | 29 | 3 | 8 |
| **Total** | **41** | **1,357** | **301** | **227** | **198** | **26** | **77** |

The baseline selects direct calls for locks, RCU, reference counts and sleep.
It infers entry and exit obligations by kind. Of 227 Python successes,
29 lacked a single invariant per block. Lean replayed all 198 emitted
certificates. The other 74 graphs had 64 unheld releases, five apparent leaks
and five state conflicts. These are analysis diagnostics. The additional
proofs address eleven unheld releases, two apparent leaks, three state conflicts
and ten Python successes without certificates.

The earlier tools at `50d2d11` selected 298 graphs from the same IR.
The updated extractor also exposes actions in `smaps_pte_range`,
`pagemap_pmd_range` and `pagemap_scan_pmd_entry`. All three now have separate certificates.
All 22 baseline Lean shards passed on the current run.

## Targeted properties

Each cell counts functions with a checked instance over functions containing
a matching operation. A dash means no matching operation. Columns overlap.
The [replay script](subsystems/replay.py) defines the exact sets.

| Scope | IRQ pairing | Blocking sites | mm references | Task references | i32 decrement |
| --- | ---: | ---: | ---: | ---: | ---: |
| seccomp | 1/1 | 1/1 | — | — | — |
| futex core | 0/3 | 0/1 | — | — | 0/4 |
| SLUB | 3/19 | — | — | — | 3/23 |
| procfs | 2/3 | 14/41 | 4/17 | 3/38 | 0/12 |
| scheduler | 1/64 | 2/19 | — | — | 0/21 |
| locking | 3/35 | 3/5 | — | — | 0/10 |
| **Total** | **10/125** | **20/67** | **4/17** | **3/38** | **3/70** |

* IRQ pairing covers direct raw spinlock IRQ and save/restore variants.
  The graph tracks a disable or saved-flags obligation separately from the lock.
* Blocking covers direct calls in `BLOCKING`, including user copies and waits.
  Adding `proc_exec_id_permission`, `proc_exec_id_lock` and `proc_fill_cache`
  expanded the denominator from 58 to 64 functions. Counting `down_read`
  adds three more, including `proc_get_vma`. In `kernel/fork.c`,
  `mmput` calls `might_sleep` before decrementing `mm_users`.
  Selected indirect callbacks also carry a sleep effect. Flow checks spinlock
  and RCU exclusion. For graphs using `checked`, `strictBlock` also rejects
  repeated acquisition of a kind and permits sleep only with mm or task
  references, no resources, or a read semaphore alone.
* The mm count includes functions calling `get_task_mm` or `mmput`. In
  the maps iterator, `m_stop` consumes the reference acquired by inlined
  `mmget_not_zero`, so only the release contributes to this count.
  The task count covers
  functions calling `get_pid_task`, with release by inlined `put_task_struct`.
  Neither count measures the numeric refcount or the file reference lifetime.
* All four functions calling `pte_offset_map_lock` in this scope are in procfs.
  Each has a checked non-null transfer and a matching unlock and unmap.
  The inline preemption calls have a sleep effect in these proofs. The direct
  blocking-call denominator excludes inline assembly.
* Arithmetic counts functions containing `add i32 x, -1`. Each checked
  decrement assumes a positive input below 2^32. Both replacement helpers
  also have a checked increment.

## Source review and proof boundaries

[Core.lean](subsystems/Core.lean) covers 27 functions using 25 distinct projections.
Two semaphore helpers share one projection, as do
`barn_get_empty_sheaf` and `barn_replace_empty_sheaf`.
For graphs using `checked`, `checked_walk` applies Flow soundness to any
finite walk starting at entry, including retries. `strict_walk` proves the
stronger sleep and acquisition checks along each such walk using the state
produced by the preceding blocks.
[Vma.lean](subsystems/Vma.lean) combines five more functions in one graph.
Exit claims apply only to normal returns.

| Source | Diagnosis and checked effect |
| --- | --- |
| kernel/seccomp.c, `seccomp_set_mode_strict` | In `do_seccomp`, the strict-mode exits pass through the common unlock. The two user copies occur outside that critical section. Two trap blocks have no return. This strengthens an existing certificate. |
| kernel/futex/core.c, `futex_q_lockptr_lock` | The apparent leak is a handoff. A changed pointer releases the old lock before retry. A normal return drops the RCU guard and keeps one spinlock. |
| mm/slub.c, `barn_get_empty_sheaf` | Only the successful trylock edge acquires the lock. Failure restores saved flags, including the already-disabled case. The decrement uses a second, locked check of `nr_empty`. The LLVM theorem assumes the value remains positive through list removal. |
| mm/slub.c, `barn_replace_empty_sheaf` and `barn_replace_full_sheaf` | Both follow the same trylock protocol. The latter has an extra early capacity rejection. Replay checks the locked test, field offsets and load/add/store operands. Given a positive source count and a combined count below 2^32 at the two loads, the LLVM adds preserve the sum without wrapping. The unlocked capacity check cannot establish that bound. |
| fs/proc/inode.c, `close_pdeo` | The source declares the unload lock held on entry and released on exit. The completion wait and callback run unlocked. Applying this summary to `proc_reg_release` and `proc_entry_rundown` accounts for the matching-file exit and the rundown loop's reacquisition. |
| fs/proc/array.c, `proc_pid_statm` | The non-null edge alone receives a reference. Replay checks that the same SSA value reaches `mmput`. The null path owns nothing. This function has no baseline Flow graph. |
| fs/proc/array.c, `proc_pid_status` | The optional mm result survives the task lock section until the null test in block 23. Only the non-null path calls `mmput`, with the original SSA value. In `task_sig`, `lock_task_sighand` transfers the lock and saved flags only on success. The signal loop preserves both until the restore in block 35. |
| fs/proc/base.c, `proc_exec_id_open` | The allocation failure, absent task and same-thread-group paths bypass the read lock. Only a successful acquisition leads to the permission check and release. |
| fs/proc/base.c, `proc_exec_id_lock` and `proc_exec_id_unlock` | Same-group calls bypass the read lock. Other callers receive it only on success. Permission denial drops it, and interruption acquires nothing. |
| fs/proc/fd.c, `seq_show` | Separate the task and files spinlocks. The files lock is released first. Both are gone before the matching exec unlock, task put and optional output callback. Failure to enter also drops the task reference. |
| fs/proc/fd.c, `proc_readfd_common` | The inlined `proc_fd_next` drops the exec lock before `proc_fill_cache` or the next iteration. A single task reference spans the loop and is consumed on all post-lookup exits. This function has no baseline Flow graph. |
| fs/proc/task_mmu.c, `smaps_pte_range`, `clear_refs_pte_range`, `pagemap_pmd_range` and `pagemap_scan_pmd_entry` | The baseline inferred a caller-held spinlock. Each function enters empty. A non-null mapping carries the lock and RCU guard across the loop, including early breaks. Null results skip cleanup. |
| fs/proc/task_mmu.c, `m_start`, `m_next`, `proc_get_vma`, `unlock_ctx_vma` and `m_stop` | The lookup state conflict and conditional release at stop share one lock context. The other three functions have no baseline graph. The session proof carries task, mm, RCU, VMA and mmap read obligations through the callbacks. |
| fs/proc/namespaces.c, `proc_ns_get_link` and `proc_ns_readlink` | Both release the read lock on access denial and after namespace lookup. The compiled readlink function has two release sites. Only the lookup path can reach `readlink_copy`, after release. |
| fs/proc/array.c, `do_task_stat` | Interrupting the read lock returns without taking it. The successful path carries an optional mm reference across siglock and the RCU-protected statistics read. After `up_read`, the same SSA null test selects `mmput` on the original pointer. |
| kernel/sched/wait.c, `do_wait_intr` and `do_wait_intr_irq` | The caller supplies the waitqueue lock. Both helpers drop it around `schedule` and return it held, including interrupted paths. The IRQ variant also enables IRQs while scheduling. |
| kernel/locking/semaphore.c, `__down`, `__down_timeout`, `__down_common` | The caller holds the semaphore spinlock with IRQs off. Each retry releases both obligations before `schedule_timeout` and restores both afterward. |

The conditional siglock contract follows `include/linux/sched/signal.h`
and `kernel/signal.c`. The helper drops the lock and restores flags before
retrying a changed sighand pointer. Replay checks the caller's flags slot.
For the three barn helpers it checks the saved interrupt bit test, the
conditional `sti` and the flags selected by the success-path phi.

In `kernel/locking/rwsem.c`, `down_read_killable` may sleep and returns zero
only after acquiring the read lock. Replay checks the zero branch and traces
the lock operands through the same task signal slot at offsets 1504 and 688
in this build. Stability of the signal pointer between loads is assumed.

For the exec helper pair, `same_thread_group` in `include/linux/sched/signal.h`
compares the task and current signal pointers. Replay checks both load
addresses, the equality branches, the permission test and all five incoming
values of the return phi. With stable group membership, `checkInvE` checks
each combination of group and outcome. `exec_projection` checks edge coverage.
`exec_handoff` uses Flow soundness on arbitrary successful and matching unlock
walks and evaluates their effects on the original actions. These results
assume the reviewed group and return conditions.

The fd callers track one matching unlock obligation on a zero result,
including same-group calls. Replay checks both calls use the task returned
by `get_pid_task`. It distinguishes `task->alloc_lock` from
`task->files->file_lock` by the field addresses and checks the matching
unlock operands in reverse order. The non-null transfer follows
`kernel/pid.c`. Each inlined put uses a locked 32-bit add of −1 at offset 40
of that task, as compiled from `include/linux/sched/task.h`. The projection
assumes this consumes one reference. It does not verify the assembly or
the deferred free.

In `mm/pgtable-generic.c`, `__pte_offset_map` takes an RCU read lock and
drops it on failure. `pte_offset_map_lock` retries a changed PMD after
releasing both resources. On success it writes the lock pointer through
its fourth argument. Replay checks that the unlock operand comes from
that stack slot. The order follows `pte_unmap_unlock` in `include/linux/mm.h`
and `pte_unmap` in `include/linux/pgtable.h`. The projection interprets the
decrement of `__preempt_count` as the end of the RCU section. The optional
`preempt_schedule_thunk` call follows both releases. This checks the compiled
paths only and assumes the output slot stays intact.

In `do_task_stat`, `scoped_seqlock_read` starts with an optimistic read.
On a sequence mismatch, `__scoped_seqlock_next` in `include/linux/seqlock.h`
takes the statistics lock with IRQ save. Replay checks the mode, lock and
flags phi inputs in block 42, the decisions in 45 and 37, the restore in 38
and the preemption count operations around the RCU section. The lock field
address is assumed non-null. The Lean graph separates the locked iteration
from the optimistic one. Both retain the thread loop. `stats_projection`
checks that forgetting the mode recovers every edge and projected action.
This checks graph correspondence under the reviewed branch conditions.
It does not prove LLVM execution refines the split graph.

### Maps iterator handoff

[The projection](subsystems/vma.py) checks the maps and smaps operations
tables and the ordered successors of 59 blocks, including both switch cases
with the same target. It follows the task and lock context from the same
`seq_file` private slot. The proof checks 108 block-entry states. Forgetting
the lock modes and restoring the four call continuations recovers every
local edge. A lookup can resume at either caller's continuation. This adds
paths while keeping the cleanup state intact.

* A missing task needs no put. A null mm or a zero `mm_users` observation
  drops the task and clears its slot. On both the first load and the failed
  compare-exchange path, reaching the increment requires a nonzero count.
  Given room below 2³¹, Lean checks the extracted i32 addition. Only a
  successful exchange enters RCU and resets both lock fields.
* Before `lock_next_vma`, the old VMA reference is dropped if present.
  Lean checks the null and unsigned error tests against the selected
  edges for every 64-bit result. Only a valid pointer is saved.
  On `-EAGAIN`, the fallback drops RCU before any scheduling thunk or
  `down_read`, resets the iterator and retries under the mmap read lock.
  A second fallback is excluded by the reloaded mode bit.
* A live iterator may advance repeatedly or stop. Stop releases the mmap
  read lock or drops the optional VMA reference and leaves RCU. Both
  paths reach `mmput` and the task decrement without a lock. Every finite
  session reaching the stop return ends empty, including early failures.

These claims assume an initially empty task slot, serialized callbacks,
stable private storage and mm pointer, live nonsaturating references,
and the reviewed atomic, preemption and semaphore effects. In
`mm/mmap_lock.c`, `lock_next_vma` restores RCU on its internal fallback
and transfers a read reference only for a valid VMA. This is a helper
contract. Show callbacks must preserve the context on return. The proof
does not cover their internals, the choice of iterator positions, progress,
or a refinement from LLVM execution to the graph.

### Scope of the checks

The helper contracts carry assumed provenance. Replay compares graph edges,
ordered projected actions and the arithmetic instructions against freshly
extracted IR. The futex RCU guard and saved-flags effects use source-reviewed
annotations. The proofs do not establish pointer identity for locks, actual
flag values, memory updates, scheduling progress, helper implementations or
the absence of unrecognized blocking calls. Outstanding cases include nested
bucket locks in `__futex_pivot_hash`, VMA selection in
`query_matching_vma` and runqueue transfers in `__schedule`.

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
LEAN_PATH="$WORK" flock "$LOCK" lake env lean -R usecases/linux/subsystems -o "$WORK/Vma.olean" \
  usecases/linux/subsystems/Vma.lean
LEAN_PATH="$WORK" flock "$LOCK" lake env lean "$WORK/Replay.lean"
flock "$LOCK" lake env lean .klean/AxiomCheck.lean
```

Omit `--extract` and its arguments to reuse existing scratch IR and reports.
The standalone Core invocation includes AxiomGate for the subsystem theorems
and rejection tests for a wrong futex postcondition, sleeping with IRQs off,
a missing reference release, a locked `mmput`, a missing flags restore,
a read lock on interruption, an optimistic restore, a second locked retry,
a read lock on denial, a missing task put, a copy before exec unlock
and an omitted page table unmap.
The VMA checks reject inverted stop and fallback branches, a missing VMA
decrement and a blocking read acquisition inside RCU. Replay audits both
imported proof files and checks the extracted routes and increment.
