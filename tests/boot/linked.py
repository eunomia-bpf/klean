"""Exercise linked replay on assembled ranges, including aliases and rejected stores."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOLVE = ROOT / ".lake/build/bin/klean-solve"


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        elf = work / "image"
        source = work / "ranges.S"
        cases = {
            "read": "endbr64; movq 8(%rdi), %rax; addq $1, %rax; ret",
            "transfer": "leaq 8(%rdi), %rsi; jmp read",
            "write": "movq %rax, 8(%rdi); ret",
            "early": "ret; ret",
            "nested": "call read; ret",
            "unfinished": "xorl %eax, %eax",
        }
        source.write_text(".text\n.globl read\n" + "".join(
            f".type {name},@function\n{name}: {body}\n.size {name},.-{name}\n"
            for name, body in cases.items()) + ".globl alias_read\n.set alias_read,read\n")
        subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,read", source, "-o", elf],
                       check=True)
        out = work / "result"
        result = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", out],
                                         cwd=ROOT, text=True)
        summary = json.loads(result)
        totals = summary["tiers"]
        frame = summary["read_only_return"]
        assert frame["tiers"]["ClosedForProperty"] == frame["with_scalar_body"] == 1
        receipt, = (out / "returns.jsonl").read_text().splitlines()
        row = json.loads(receipt)
        assert row["may_write_gpr"] == [0, 4]
        # Keep the file fixed. Reject a wrong symbol and a split within ENDBR64.
        bad = work / "bad.txt"
        with bad.open("w") as proposals:
            prefix = [int(row["pc"], 16), row["size"], row["symbol"][0]]
            print(*prefix, 0, *row["widths"][:-1], file=proposals)
            print(*prefix, row["symbol"][1], 2, 2, *row["widths"][1:-1], file=proposals)
        output = subprocess.check_output(
            ["lake", "env", "lean", "-DwarningAsError=true", "solver/isa/SymbolReplay.lean"],
            cwd=ROOT, env=dict(os.environ, LEANCC_IMAGE=str(elf), LEANCC_SPANS=str(bad)), text=True)
        assert "closed " not in output
        assert totals["Extracted"] == len(cases) and totals["ClosedForProperty"] == 2
        rows = [json.loads(line) for line in (out / "linked.jsonl").read_text().splitlines()]
        assert {row["exit"]: row["symbols"] for row in rows} == {
            "return": ["alias_read", "read"], "direct_jump": ["transfer"]}
        # Reverse the direction of the memory move, retaining the same length.
        image = elf.read_bytes()
        load = bytes.fromhex("488b4708")
        assert image.count(load) == 1
        elf.write_bytes(image.replace(load, bytes.fromhex("48894708")))
        changed = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", work / "changed"],
                                          cwd=ROOT, text=True)
        assert json.loads(changed)["tiers"]["ClosedForProperty"] == 1
        assert json.loads(changed)["read_only_return"]["tiers"]["ClosedForProperty"] == 0


if __name__ == "__main__":
    main()
