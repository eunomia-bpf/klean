# Inline assembly replay

Run the extractor tests from the repository root with Lean, Clang and
`llvm-mc` on PATH. Both LLVM targets must be available. No kernel build
is needed for these tests.

```sh
lake build
python3 -m unittest discover -s tests/extractor
```

## Linux 7.4.0+ inline assembly hardware specification report

[Aggregate counts](linux-7.4-asm.json) use the same compile database as
the [whole-kernel scoreboard](../../docs/whole-kernel-scoreboard.md).
Set `BUILD` to the existing build directory and `WORK` to an empty scratch
directory. Using fresh IR matters because the extractor reuses existing
files by path. The input digest includes absolute source paths.

```sh
python3 tools/kernel_extract.py --build-dir "$BUILD" --work-dir "$WORK/ir" \
  --jobs 4 --asm-jsonl "$WORK/sites.jsonl" &&
python3 tools/asm_discharge.py "$WORK/sites.jsonl" --json "$WORK/report.json" \
  --mapping "$WORK/index.jsonl" --lean-dir "$WORK/proofs"
```

The index maps each source, function, block and instruction to its category
and, where applicable, a key in the report's `instructions` table.
`site_sha256` covers the full input record including operands and constraints
using sorted keys and compact JSON. The replay also accepts a nested
`Asm.Key` with `source`, `function` and `site`, normalizing to the flat
layout for this digest. Each distinct canonical instruction is assembled
once. Lean checks shards of up to 32 instructions. AxiomGate checks both
the general effect theorem and a concrete execution. Omit `--lean-dir`
to discard the shards.

The scoreboard at `50d2d11` joined the continuation of a multiline
`callbr` with the rest of the function. The ordered subsequence ending at
the first `callbr` per function (`through_first_callbr`) matches all 20,436
sites from that revision on this IR. The current parser also sees 1,633
sites after those branches. The 45 standalone assembly inputs contribute
no LLVM functions. ARM64 tests are separate from the kernel totals.

## What is checked

- An empty side-effecting memory clobber with only clobber constraints
  emits zero instructions. The 32 empty statements with input dependencies
  remain in the trusted category.
- On x86-64, LLVM assembles and disassembles a canonical AT&T instance.
  The translation to `X86.Instr` and LLVM's byte decoding are trusted.
  For arbitrary running states, Lean checks the general registers,
  memory, instruction pointer and stop status after `X86.step`. The
  concrete checks also exercise selected flags. The `lock` prefix is
  recorded for sequential execution. Indexed memory bit tests include the
  noncanonical address fault. A data effect can describe a fault and does
  not establish success on every state. Concurrency is outside this proof.
- On AArch64, Lean decodes the assembled word, proves error-free
  progression for any error-free state fetching that word, and checks a
  concrete `stepi`. Barriers and LSE operations retain encodings in the
  trusted category when the pinned semantics cannot execute them.
- `PrivAsmTCB` includes every unsupported case, even unprivileged
  instructions. Its reason counts are disjoint, with `callbr` taking
  precedence over alternatives. An assembly or Lean failure aborts the
  replay before publishing a new report.

Canonical operands stand for one register allocation and addressing form.
These proofs leave the correspondence to actual relocation values,
compiler constraints, clobbers and enclosing C contracts open.
