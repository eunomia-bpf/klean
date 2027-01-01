"""Bind range-bound receipts to the symbol and extent that generated them.

Two sized functions with internal jumps go through the existing range-bound
path. The unchanged receipt must pass, while independently substituting a
different symbol index, or truncating a function at an internal jump while
retaining its symbol, must be rejected at the receipt claim.
"""
import json
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOLVE = ROOT / ".lake/build/bin/klean-solve"


def body_literal(row):
    raw = bytes.fromhex(row["bytes"])
    blocks, pos = [], 0
    for width in row["widths"]:
        blocks.append(", ".join(str(b) for b in raw[pos:pos + width]))
        pos += width
    assert pos == len(raw)
    return "[[" + "], [".join(blocks) + "]]"


def rejected(path, work, needle):
    result = subprocess.run(["lake", "env", "lean", path], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert result.returncode, (path, result.stdout)
    assert "is false" in result.stdout, result.stdout
    if needle:
        assert needle in result.stdout, result.stdout
    return result


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        source, elf, out = work / "jumps.S", work / "jumps", work / "bounds"
        cases = {
            "backward": "jmp 2f; 1: ret; 2: xor %eax,%eax; jmp 1b",
            "split": "test %edi,%edi; je 1f; jmp 2f; 1: inc %eax; 2: jmp backward",
        }
        source.write_text(".text\n.globl backward\n" + "".join(
            f".type {name},@function\n{name}: {body}\n.size {name},.-{name}\n"
            for name, body in cases.items()))
        subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,backward",
                        source, "-o", elf], check=True)
        result = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", out],
                                         cwd=ROOT, text=True)
        report = json.loads(result)["range_bound"]
        assert report["tiers"] == dict(Extracted=2, LocallyCertified=2,
                                       ConditionallyMachineVerified=2, ClosedForProperty=2)
        rows = [json.loads(line) for line in
                (out / "range-bounds.jsonl").read_text().splitlines()]
        by_name = {row["symbols"][0]: row for row in rows}
        assert by_name["backward"]["ranks"] == [4, 1, 3, 2]
        assert by_name["split"]["ranks"] == [4, 3, 2, 2, 1]
        assert all(row["steps"] == 4 for row in rows)
        proof = (out / "RangeBounds.lean").read_text()
        # The unchanged receipt passes.
        intact = subprocess.run(["lake", "env", "lean", out / "RangeBounds.lean"],
                                cwd=ROOT, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        assert intact.returncode == 0, intact.stdout

        backward, split = by_name["backward"], by_name["split"]
        assert backward["symbol"] != split["symbol"]
        # Substitute a different symbol index, retaining pc, body, ranks.
        anchor = f"⟨{backward['table']}, {backward['symbol']}, {int(backward['pc'], 16)},"
        assert proof.count(anchor) == 1, anchor
        wrong_symbol = work / "WrongSymbol.lean"
        wrong_symbol.write_text(proof.replace(
            anchor, f"⟨{backward['table']}, {split['symbol']}, {int(backward['pc'], 16)},", 1))
        rejected(wrong_symbol, work, None)

        # Truncate backward at its first internal jump (to the xor block),
        # retaining the symbol, with ranks/steps shrunk consistently so that
        # only the extent no longer containing the jump target can fail.
        truncated = backward["widths"][:2]
        raw = bytes.fromhex(backward["bytes"])
        head, pos = [], 0
        for width in truncated:
            head.append(", ".join(str(b) for b in raw[pos:pos + width]))
            pos += width
        anchor = f"{body_literal(backward)}, [{', '.join(map(str, backward['ranks']))}], {backward['steps']}"
        assert proof.count(anchor) == 1, anchor
        wrong_extent = work / "TruncatedExtent.lean"
        truncated_body = "[[" + "], [".join(head) + "]]"
        wrong_extent.write_text(proof.replace(anchor, f"{truncated_body}, [2, 1], 2", 1))
        rejected(wrong_extent, work, None)


if __name__ == "__main__":
    main()
