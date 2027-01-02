# SSA preemption balance on a guarded return

The Linux 7.4 minimal x86-64 replay increased **ClosedForProperty from
32 to 141 of 645 guarded functions** (21.86%). All 32 baseline entries
remain. Each function counts once, even with several matching paths.
The 141 distinct entry addresses exclude the separate 982 preserving ELF ranges.

| Measurement on 2027-01-02 UTC | Functions |
| --- | ---: |
| Extracted from 773 C units | 16,979 |
| Guarded Flow certificates | 645 |
| Call-frame certificates | 2,757 |
| Locally certified and conditionally machine verified | 3,402 |
| Closed on a nonzero, nonwrapping return path | 141 |
| With an executed direct call | 61 |
| With a call between the outer updates | 50 |
| With a callee updating the same word and restoring it | 16 |
| With that callee pair inside the outer holding | 13 |

The baseline at `edb352b5` and the extended checker used the same
[minimal build](whole-kernel-scoreboard.md#minimal-build-and-assembly-accounting)
and extracted IR with Clang 19.1.7 and Lean 4.35.0. The original
straight-line receipt is unchanged. Digests identify the inputs.

| Replay output | Value |
| --- | --- |
| ELF SHA-256 | `b5e00266640e16f98e4942e49864421bfcf0172c511b74f309b21d7b4f21780b` |
| Function | `strict_work_handler` at `0xffffffff810ab4d0` |
| SSA hash | `743a15937e27e25d299ae94f1436824c02a8f77f8312aa34155bd2c074a10a16` |
| GS object | `__preempt_count` at `0xffffffff8187d010`, 8 bytes |
| Executed bytes | `f30f1efa6548ff05341b7d006548ff0d2c1b7d007401c3` |
| Receipt | `counter0`, 23 bytes of a 29-byte symbol |

## Where coverage stops

At the baseline, 182 guarded functions fell outside the three-action
filter. Of the other 463, 391 failed SSA selection. Whole-function
inspection found both a non-intrinsic call and a store in 215, a call
alone in 154, a store alone in 8, and neither in 14. Of 72 matching SSA
walks, 71 linked and 32 had matching machine walks.

The current driver discovers returning instruction sequences by executing
candidate inputs with the ISA interpreter. It then matches ordered caller
updates, direct call names, normalized branch outcomes and store counts
against a walk through the original SSA blocks. Only the selected release
must feed the checked assume, truncation and false edge. Alternative
release blocks may occur on other arms.

| Filter on guarded functions | Remaining |
| --- | ---: |
| Guarded candidate | 645 |
| Single resource and selected counter object | 645 |
| Unique SSA name | 635 |
| Linked function and eight-byte object | 635 |
| Returning machine walk with one outer pair | 209 |
| Matching guarded SSA walk and executable mapping | 141 |
| Checked invocation and audited proof | 141 |

Among the selected functions, 123 cross more than two SSA blocks and
14 have more than three projected actions in the full CFG. The search
uses finite input examples, excludes repeated PCs and indirect calls,
and can miss feasible paths. A failed search gives no counterexample.

## What closes

A live CPU starts at the named entry with a local GS word `n` satisfying
`0 < n < 2^64 - 1`. The original five-instruction proof covers this entire
domain. For the remaining functions, `Fast.domain` selects inputs that
follow the recorded walk, including address, stack, return and nested
headroom checks. A kernel-checked witness proves the domain nonempty.
The theorem covers every input in that domain. Restoration follows from
the proof. A witness makes no claim about reachability in a live kernel.

There are 82 executed CALL instructions in the receipts. For example,
`rhtab_map_delete_elem` at `0xffffffff8111bc60` calls `rhtab_lookup_elem`
at `0xffffffff8111bc70` with the outer holding live. The callee enters at
`0xffffffff8111f5f0`, updates the same GS word at `0xffffffff8111f608`
and `0xffffffff8111f786`, and returns before the outer release.
The receipt records 41 instructions including both returns.

`Fast.symbolWalk` checks the active symbol's extent and the relative
CALL target. Lean checks the named ELF symbols, executable mapping and
actual bytes, then decodes the slices. `Fast.run_path` proves machine
steps and counter preservation across each segment. It tracks the saved
continuation, stack pointer and depth at each call. A nested RET must
restore all three. A nested release cannot consume its caller's holding.
Unit INC/DEC and immediate ADD/SUB use the decoded length and distinct
carry semantics. Stack saves, CALL pushes and scalar stores require
byte separation from the observed word. The full calling convention
remains outside the counter guarantee.

`CounterTransfer.routed` proves a walk from the original CFG entry,
exclusion safety and empty exit holdings using the original invariant.
It concatenates the selected block actions on each side of the DEC
branch. The resulting two-block projection must pass its own Flow
check. Concrete execution supplies its observations at entry, after
the branch and after RET, with an interior ownership cut after INC.
All equal-length paths on the selected CPU agree at the three cuts.

## Inspect the proof dependencies

`tests/resource/preempt_deps.lean` breadth-first searches theorem bodies
with `Expr.getUsedConstants`. It fails if any requested endpoint is
unreachable. The following lines are its output for the two production
roots. Each arrow denotes a direct constant reference in the proof term.

```text
Solver.EndToEnd.LinkedCounter.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.FlowOwnership.verified -> UPred.ownM_update_frame -> Iris.BI.sep_mono_left
Solver.EndToEnd.LinkedCounter.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.FlowOwnership.verified -> UPred.ownM_update_frame -> UPred.bupd_ownM_update
Solver.EndToEnd.LinkedCounter.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.CounterTransfer.reducible -> MoverLogic.thread_effect_reducible
Solver.EndToEnd.LinkedCounter.closed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.CounterTransfer.moves -> MoverLogic.right_commute_state
Solver.EndToEnd.LinkedCounter.Fast.replay -> Solver.EndToEnd.LinkedCounter.Fast.closed -> Solver.Certificate.CounterTransfer.routed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.FlowOwnership.verified -> UPred.ownM_update_frame -> Iris.BI.sep_mono_left
Solver.EndToEnd.LinkedCounter.Fast.replay -> Solver.EndToEnd.LinkedCounter.Fast.closed -> Solver.Certificate.CounterTransfer.routed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.FlowOwnership.verified -> UPred.ownM_update_frame -> UPred.bupd_ownM_update
Solver.EndToEnd.LinkedCounter.Fast.replay -> Solver.EndToEnd.LinkedCounter.Fast.closed -> Solver.Certificate.CounterTransfer.routed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.CounterTransfer.reducible -> MoverLogic.thread_effect_reducible
Solver.EndToEnd.LinkedCounter.Fast.replay -> Solver.EndToEnd.LinkedCounter.Fast.closed -> Solver.Certificate.CounterTransfer.routed -> Solver.Certificate.CounterTransfer.transfer -> Solver.Certificate.CounterTransfer.moves -> MoverLogic.right_commute_state
```

The Iris path frames ownership updates. The authoritative view also uses
`Shared.stateInterp_update` and `Shared.view_update`. For the observed
pair, `CounterTransfer.reducible` constructs a verified yielding thread
and obtains acceptance of each effect sequence realizing its judgment.
`CounterTransfer.moves` supplies both execution orders for an enabled
operation on a distinct thread's cell. These paths establish dependencies
of the checked proof terms. They do not establish that every possible
proof of balance needs those libraries.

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
export LEAN_NUM_THREADS=1
lake build Solver.Certificate.CounterTransfer Solver.EndToEnd.LinkedCounter EnvSpec.Flow Solver.AxiomGate
lake env lean -j1 -DwarningAsError=true tests/resource/preempt_deps.lean
python3 -m unittest discover -s tests/resource -p test_linked_counter.py
python3 extractor/llvm/extract.py --build-dir "$BUILD" --work-dir "$WORK/ir" \
  --pack tests/extractor/preempt.toml --jobs 2 \
  --asm-jsonl "$WORK/sites.jsonl" --json "$WORK/extract.json"
python3 solver/flow/linked_counter.py "$BUILD/vmlinux" --ir "$WORK/ir" \
  --pack tests/extractor/preempt.toml --work "$WORK/return"
cat "$WORK/return/counter.json"
```
