# Whole-kernel extraction and local verification scoreboard

Measured 2026-12-31 with the public `klean-extract` and `klean-solve` commands.
All compiled C units are included; no call allowlist or handwritten target
proof is used. Local resource certificates and sequential ISA certificates
are separate obligations, not a compositional whole-kernel safety theorem.

## Inputs and extraction

| Input | Value |
| --- | --- |
| Linux revision | `f69035c81d74357401522b7e4275fa6d7f482a85` (`7.4.0+`) |
| Configuration | Existing `build-minimal`, unchanged |
| Config SHA-256 | `55270e65c591b8f013435708716d5629223a4e97619eab11c448e72c4df92edc` |
| Compilation database SHA-256 | `09c08aad8a502ce306bf7229c331150f0e24714f6a566b4a3b84145a7683ae3d` |
| Compiler / proof checker | Clang 19.1.7 / Lean 4.35.0 |
| Resource rules | [resources.toml](../usecases/linux/packs/resources.toml) |
| Resource rules SHA-256 | `918bcd5ea755763ed6215b1717bffd919014d5c4a2301f77160d5fe2ef39314c` |

| Population | Count |
| --- | ---: |
| Compilation database records | 818 |
| C translation units parsed | 773 |
| Standalone assembly inputs, outside LLVM extraction | 45 |
| Functions extracted | 16979 / 16979 |
| IR operations | 826857 |
| Unknown operations | 0 |
| Inline assembly sites | 22069 |
| LLVM atomic operations | 0 |

The older 20,436-site count ended at the first multiline `callbr` in each
function. The current parser retains the remaining 1,633 sites. The 818
compilation records comprise 773 C inputs and 45 standalone assembly inputs;
they are not 818 LLVM translation units.

## Local resource obligations

Both columns use identical IR, rules, empty default boundaries and function
population. The initial semantics removed every occurrence of a released kind;
the corrected semantics removes exactly one occurrence.

| Status | Initial | One-occurrence release |
| --- | ---: | ---: |
| candidate | 1769 | 1860 |
| inactive | 14528 | 14528 |
| release-unheld | 487 | 429 |
| state-conflict | 133 | 98 |
| exit-conflict | 62 | 64 |
| forbidden-held | 0 | 0 |
| unsupported | 0 | 0 |

The corrected checker accepts 92 previously inconclusive functions and
withdraws one previous candidate (`wb_writeback`), a net increase of 91.
All 773 emitted LLVM modules are byte-identical between the two runs.

All **1860 candidates** passed Lean replay and AxiomGate, with
**0 failed shards**. The warm pass reused
**1860 checked receipts** and all **773** unit records.
The active resource projection covers 2451 functions; 1860/2451
(75.89%) pass. Functions marked inactive have no projected
resource obligation and do not count as certified. See the
[subsystem report](../usecases/linux/SUBSYSTEM_REPORT.md) for scope totals.

The call graph retains 52039 resolved direct calls,
27284 external calls, 1902 ambiguous calls
and 2835 indirect calls. Resolution alone does not
prove any callee's effect. Unlisted calls, conditional acquisitions, inline
lock implementations, object identity and callback pairing remain outside
this local projection. No end-to-end closure percentage is claimed.

## Monotonic assembly trust ledger

`PrivAsmTCB` includes all unsupported cases, including unprivileged ones.
The classification and canonical input digest match the existing
[assembly baseline](../tests/extractor/linux-7.4-asm.json).

| Measurement | Sites | Empty memory clobbers | x86lean | LNSym | PrivAsmTCB | Residual delta |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Existing baseline | 22069 | 4427 | 11365 | 0 | 6277 | - |
| Initial sweep | 22069 | 4427 | 11365 | 0 | 6277 | 0 |
| One-occurrence release sweep | 22069 | 4427 | 11365 | 0 | 6277 | 0 |

There are 87 canonical certificates and
15792 / 22069 discharged sites
(71.56%).
Canonical assembly input SHA-256:
`1002fef04e1e2e36631e78f454aee0a9d973198ab475baa0a3d1109d9278c00e`.
No ISA coverage improvement is attributed to the resource change. Sequential
canonical-operand checks do not establish actual compiler-constraint,
relocation or concurrent-execution correspondence.

## Wall time and reproduction

Times include process startup and any shared-lock wait; they are measurements,
not performance guarantees. The full extractor runs Clang one TU at a time.

| Phase | Initial seconds | One-occurrence release seconds |
| --- | ---: | ---: |
| extract | 219.1 | 208.16 |
| flow_cold | 99.142 | 96.355 |
| flow_warm | 11.049 | 2.866 |
| asm | 17.588 | 7.912 |

The warm local Flow pass measured 2.866 seconds. The design's incremental
end-to-end target is not assessed: `klean-solve end2end` is not implemented
at this revision. Extraction, local Flow and assembly are replayed separately.

From the repository root, build under the shared lock and select an empty
external output directory:

```sh
export LAKE_JOBS=2
LOCK=/path/to/shared/build.lock
flock "$LOCK" lake build Solver EnvSpec Extractor Klean klean-extract klean-solve klean
flock "$LOCK" lake env lean .klean/AxiomCheck.lean
python3 usecases/linux/scripts/sweep.py \
  --source-dir /path/to/linux \
  --build-dir /path/to/build-minimal \
  --work-dir /tmp/klean-linux-sweep --lock "$LOCK"
```

The runner invokes `klean-extract llvm --jobs 1 --pack resources.toml`,
`klean-solve cache --pack resources.toml --jobs 2` twice, then `klean-solve asm`.
It records exact arguments through its source and separate logs, compares the
input digests before/after, checks extraction/Flow population agreement, and
requires all candidate receipts. Reports are `extract.json`, `graph.jsonl`,
`flow-cold.log`, `flow-warm.log`, `asm.json`, `asm-index.jsonl`, and
`summary.json`. IR, caches and generated proofs remain external. The
[pack instructions](../usecases/linux/packs/README.md) include the focused
callback-interface replay.
