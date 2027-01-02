# SSA preemption balance on a guarded return

The minimal x86-64 build yielded **32 closed SSA functions** with a
counter write. This is a subset of the preemption row, counted by function.
The 982 preserving ELF ranges contribute no additional functions here.

| Measurement on 2027-01-01 UTC | Functions |
| --- | ---: |
| Extracted from 773 C units | 16,979 |
| Guarded Flow certificates | 645 |
| Call-frame certificates | 2,757 |
| Locally certified and conditionally machine verified | 3,402 |
| Closed on a nonzero, nonwrapping return path | 32 |

The baseline at `beeee83a` and the extended checker used the same
[minimal build](whole-kernel-scoreboard.md#minimal-build-and-assembly-accounting)
and the same fresh IR extraction with Clang 19.1.7 and Lean 4.35.0.
There were **32 distinct entry addresses**. The original receipt below
was unchanged. Digests identify inputs for provenance.

| Replay output | Value |
| --- | --- |
| ELF SHA-256 | `b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b` |
| Function | `strict_work_handler` at `0xffffffff810ab4d0` |
| SSA hash | `743a15937e27e25d299ae94f1436824c02a8f77f8312aa34155bd2c074a10a16` |
| GS object | `__preempt_count` at `0xffffffff8187d010`, 8 bytes |
| Executed bytes | `f30f1efa6548ff05341b7d006548ff0d2c1b7d007401c3` |
| Receipt | `counter0`, 23 bytes of a 29-byte symbol |

## Where coverage stops

The driver's `profile` records the number remaining after each step.
The 2,757 call-frame certificates have no selected updates and cannot
contribute a counter pair.

| Filter on active functions | Remaining | Removed |
| --- | ---: | ---: |
| Local guarded certificate | 645 | — |
| Three projected actions | 463 | 182 |
| One guarded pair and a supported SSA walk | 72 | 391 |
| Unique SSA name | 72 | 0 |
| Linked function and eight-byte object | 71 | 1 |
| Matching instruction walk | 32 | 39 |
| Checked invocation and audited proof | 32 | 0 |

Of the 391 rejected at SSA matching, 369 contain a non-intrinsic call
and 223 contain a store, with 215 containing both. These are whole-function
features. A call or store on a skipped arm need not prevent closure.
The driver selects simple walks, normalizes inverted comparisons, and
requires the DEC zero output to feed the conditional through the checked
assume and truncation sequence. It follows the false SSA edge. Multiple
pairs, unsupported predicates and executed calls remain outside this check.

## What closes

A live CPU starts at the named entry with a local GS word `n` satisfying
`0 < n < 2^64 - 1`. The original five-instruction proof covers this entire
domain. For each additional function, `Fast.domain` selects the inputs
that follow one recorded walk. It computes control from the entry CPU
and checks instruction boundaries, liveness, addresses and stack position.
It never tests that the counter was restored. A kernel-checked input
witness rules out an empty domain. The theorem quantifies over **all**
inputs in that domain. A witness is a virtual CPU example, with no claim
that a particular live kernel reaches it.

Of the 31 new receipts, 25 cross more than two SSA blocks.
For example, `__update_idle_core` follows blocks 0, 2, 3, 10, 12 and 14
in 20 instructions. The driver records the ordered PCs and lengths because
taken branches can skip bytes. Lean checks each selected slice against
the named function and executable mapping, decodes it again, and uses
actual x86 steps. Scalar operations and internal jumps preserve memory.
Both RIP-relative GS addresses must resolve to the same named object.
The word rises to `n + 1`, DEC restores `n` and clears ZF, and RET
preserves the word even if its destination faults.

`CounterTransfer.routed` proves a walk from the original CFG entry,
exclusion safety and empty exit holdings using the original invariant.
It concatenates the selected block actions on each side of the DEC
branch. The resulting two-block projection must pass its own Flow
check. Concrete execution supplies its observations at entry, after
the branch and after RET, with an interior ownership cut after INC.
All equal-length paths on the selected CPU agree at the three cuts.

Every receipt audits proof terms and axioms. The new route passes through
`LinkedCounter.Fast.replay`, `Fast.closed` and `CounterTransfer.routed`.
Both it and `LinkedCounter.closed` use `CounterTransfer.transfer`, which uses
`FlowOwnership.verified` and `Shared.stateInterp_update` through
`Shared.view_update` for framed Iris ownership. Both routes use
`UPred.ownM_update_frame`. For each observed change,
`CounterTransfer.moves` applies `counter_valid` and
`MoverLogic.right_commute_state` to give both orders of execution with
an enabled operation on another thread's distinct cell.

This is a sequential byte execution with immutable loaded text and local
virtual data. The commutation result concerns the projected operations
on distinct cells. It does not cover concurrent writes to the same word,
page translation or runtime text changes. Extraction, SSA projection
and the correspondence between SSA and x86 data predicates are outside
Lean. Compiler equivalence, zero-entry scheduling, wraparound and
executions outside the selected paths remain open.

## Preemption between the instructions

`LinkedCounter.Receipt` also carries `LinkedCounter.Preempted`, proved by
`LinkedCounter.preempt` from the same decoded bytes. It instantiates
`Resource.Shared.Adequate` with a block whose actions are `acq 1` and `rel 1`.
Each selected instruction maps to zero or one shared counter step. This holds
for every split of the entry word into an outside frame and an own share, and
the share is returned when the call stack empties. Between two selected
instructions an outside step may change other data memory and other CPUs.

The following are assumptions of that statement, not consequences of the bytes:
outside steps keep this CPU's registers and flags, the text, and the counter
word. Selected steps stop once RSP leaves its entry value. There is no fairness
claim, and no atomicity claim against another writer of the word.

## Reproduce

Set `BUILD` to the reference kernel build and `WORK` to a fresh directory.
The replay reports only the functions certified by this linked check in
its tier counts. The broader Flow totals above include independent
checks from the [whole-kernel sweep](whole-kernel-scoreboard.md).

```sh
export LAKE_JOBS=2
lake build
python3 tests/resource/test_linked_counter.py
python3 extractor/llvm/extract.py --build-dir "$BUILD" --work-dir "$WORK/ir" \
  --pack tests/extractor/preempt.toml --jobs 2 \
  --asm-jsonl "$WORK/sites.jsonl" --json "$WORK/extract.json"
python3 solver/flow/linked_counter.py "$BUILD/vmlinux" --ir "$WORK/ir" \
  --pack tests/extractor/preempt.toml --work "$WORK/return"
cat "$WORK/return/counter.json"
```
