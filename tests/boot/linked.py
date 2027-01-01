"""Exercise linked replay on assembled ranges, including aliases and rejected stores."""
import json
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
            "setup": "endbr64; push %rbp; mov %rsp,%rbp; push %r13; sub $32,%rsp; "
                     "mov 32(%rsp),%rdx; call read; ret",
            "pivot": "mov %rax,%rsp; call read; ret",
            "escape": "push %rbp; mov %rax,8(%rsp); call read; ret",
            "shrink": "sub $-8,%rsp; call read; ret",
            "split": "je read; call read; ret",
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
        totals = json.loads(result)["tiers"]
        assert totals["Extracted"] == len(cases) and totals["ClosedForProperty"] == 2
        rows = [json.loads(line) for line in (out / "linked.jsonl").read_text().splitlines()]
        assert {row["exit"]: row["symbols"] for row in rows} == {
            "return": ["alias_read", "read"], "direct_jump": ["transfer"]}
        report = json.loads(result)["prologues"]
        assert report["tiers"]["Extracted"] == len(cases)
        assert report["tiers"]["ClosedForProperty"] == 2 and report["with_stack_setup"] == 1
        calls = [json.loads(line) for line in (out / "prologues.jsonl").read_text().splitlines()]
        assert {r["symbols"][0]: r["depth"] for r in calls} == {"nested": 8, "setup": 56}
        for row in calls:
            assert row["target"] == rows[0]["pc"]
            assert int(row["resume"], 16) == int(row["pc"], 16) + sum(row["widths"])
        # Reverse the direction of the memory move, retaining the same length.
        image = elf.read_bytes()
        load = bytes.fromhex("488b4708")
        assert image.count(load) == 1
        image = image.replace(load, bytes.fromhex("48894708"))
        # Change the stack allocation to an upward adjustment.
        reserve = bytes.fromhex("4883ec20")
        assert image.count(reserve) == 1
        elf.write_bytes(image.replace(reserve, bytes.fromhex("4883c420")))
        changed = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", work / "changed"],
                                          cwd=ROOT, text=True)
        assert json.loads(changed)["prologues"]["tiers"]["ClosedForProperty"] == 1
        assert json.loads(changed)["tiers"]["ClosedForProperty"] == 1


if __name__ == "__main__":
    main()
