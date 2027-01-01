# SSA preemption balance on a guarded return

The minimal x86-64 build yielded **one closed SSA function** with a
counter write. This is a subset of the preemption row, counted by function.
The 982 preserving ELF ranges contribute no additional functions here.

| Measurement on 2027-01-01 UTC | Functions |
| --- | ---: |
| Extracted from 773 C units | 16,979 |
| Guarded Flow certificates | 645 |
| Call-frame certificates | 2,757 |
| Locally certified and conditionally machine verified | 3,402 |
| Closed for the nonzero, nonwrapping invocation | 1 |

The [minimal build](whole-kernel-scoreboard.md#minimal-build-and-assembly-accounting)
and the full IR snapshot match the reference digests. The replay used
Lean 4.35.0, Clang 19.1.7 and the changes here on `a298668a`.

| Replay output | Value |
| --- | --- |
| ELF SHA-256 | `b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b` |
| Function | `strict_work_handler` at `0xffffffff810ab4d0` |
| SSA hash | `743a15937e27e25d299ae94f1436824c02a8f77f8312aa34155bd2c074a10a16` |
| GS object | `__preempt_count` at `0xffffffff8187d010`, 8 bytes |
| Executed bytes | `f30f1efa6548ff05341b7d006548ff0d2c1b7d007401c3` |
| Receipt | `counter0`, 23 bytes of a 29-byte symbol |

## What closes

A live CPU starts at the named entry with a local GS word `n` satisfying
`0 < n < 2^64 - 1`. The loaded bytes execute ENDBR64, INCQ, DECQ, JE and
RET. The word goes from `n` to `n + 1` and back to `n`. DEC clears ZF, so
the call on the zero arm cannot execute. RET preserves the word even
when the target faults. The claim does not require a successful return
to the caller.

The driver reconstructs the guarded CFG from the
[pack](../tests/extractor/preempt.toml), checks the flag use and selects
the false successor. Lean checks the CFG invariant, both named ELF symbols,
the executable load, decoding and both effective addresses. It supplies
the control and effects obligations of `Flow.verified` at the actual block
boundaries. The selected CPU's paths agree at the increment, branch and
return cuts. The intermediate holding is exactly one unit.

The generated theorem audits its proof terms as well as its axioms.
`LinkedCounter.closed` calls `CounterTransfer.transfer`. The latter uses
`FlowOwnership.verified` and `Shared.stateInterp_update` through
`Shared.view_update` for framed Iris ownership. Both routes use
`UPred.ownM_update_frame`. For each observed change,
`CounterTransfer.moves` applies `counter_valid` and
`MoverLogic.right_commute_state` to give both orders of execution with
an enabled operation on another thread's distinct cell.

This is a sequential byte execution with immutable loaded text and local
virtual data. The commutation result concerns the projected operations
on distinct cells. It does not cover concurrent writes to the same word,
page translation or runtime text changes. Input extraction and the SSA
projection are outside Lean. The proof covers the stated invocation
domain only. Zero-entry scheduling and wraparound remain open.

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
