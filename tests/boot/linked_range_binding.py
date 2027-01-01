"""Reject forged ELF64 range certificates with stale symbol extents and slots.

Offline check, independent of rank search: assemble two sized functions
with internal jumps, replay the existing range-bound path, confirm the
unchanged receipt passes, then require kernel rejection for a substituted
symbol index and for a body truncated at an internal jump while its
symbol (and the original rank list) is retained.
"""
import json
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOLVE = ROOT / ".lake/build/bin/klean-solve"

# backward: jmp over a ret to the final jmp back into the middle.
# split: conditional jump to a middle block, then an unconditional jmp.
CASES = {
    "backward": "jmp 2f; 1: ret; 2: xor %eax,%eax; jmp 1b",
    "split": "test %edi,%edi; je 1f; jmp 2f; 1: inc %eax; 2: jmp backward",
}


def claim(row, *, symbol=None, body=None, values=None, steps=None):
    raw = bytes.fromhex(row["bytes"])
    chunks, pos = [], 0
    for width in row["widths"]:
        chunks.append(list(raw[pos:pos + width]))
        pos += width
    assert pos == len(raw)
    return (f"⟨{row['table']}, {row['symbol'] if symbol is None else symbol}, "
            f"{int(row['pc'], 16)}, {chunks if body is None else body}, "
            f"{row['ranks'] if values is None else values}, "
            f"{row['steps'] if steps is None else steps}⟩")


def run_lean(path):
    return subprocess.run(["lake", "env", "lean", path], cwd=ROOT,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        source, elf, out = work / "functions.S", work / "functions", work / "bounds"
        source.write_text(".text\n.globl backward\n" + "".join(
            f".type {name},@function\n{name}: {body}\n.size {name},.-{name}\n"
            for name, body in CASES.items()))
        subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,backward",
                        source, "-o", elf], check=True)
        subprocess.check_output([SOLVE, "linked", elf, "--work-dir", out],
                                cwd=ROOT, text=True)
        rows = [json.loads(line) for line in
                (out / "range-bounds.jsonl").read_text().splitlines()]
        assert {row["symbols"][0] for row in rows} == set(CASES)
        assert all(len(row["widths"]) > 1 and row["residual"] == [] for row in rows)

        proof = (out / "RangeBounds.lean").read_text()
        intact = run_lean(out / "RangeBounds.lean")
        assert intact.returncode == 0, intact.stdout

        marked = next(r for r in rows if r["symbols"] == ["backward"])
        other = next(r for r in rows if r["symbols"] != marked["symbols"])
        assert marked["bytes"].endswith("ebfb")  # last chunk is the internal jump
        assert marked["symbol"] != other["symbol"]

        def forged(name, row, forged_claim):
            original = claim(row)
            assert proof.count(original) == 1, (name, original)
            path = work / f"{name}.lean"
            path.write_text(proof.replace(original, forged_claim, 1))
            result = run_lean(path)
            assert result.returncode != 0 and "is false" in result.stdout, \
                (name, result.stdout)

        # A different symbol slot must not certify the same extent.
        forged("StaleSymbol", marked, claim(marked, symbol=other["symbol"]))
        # Dropping the last chunk (the jump back into the function) while
        # retaining the symbol and its original rank list must fail.
        raw = bytes.fromhex(marked["bytes"])
        chunks, pos = [], 0
        for width in marked["widths"]:
            chunks.append(list(raw[pos:pos + width])); pos += width
        forged("TruncatedExtent", marked, claim(marked, body=chunks[:-1]))


if __name__ == "__main__":
    main()
