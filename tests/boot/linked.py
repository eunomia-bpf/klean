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
            "select_value": ("movzbl 8(%rdi,%r12,2), %eax; shrl $2, %eax; "
                             "cmpq $0, (%rsi); cmovne %edx, %eax; sete %cl; ret"),
            "split_path": "testq %rdi, %rdi; je 1f; movslq (%rdi), %rax; ret; 1: xor %eax,%eax; ret",
            "back_edge": "1: dec %ecx; jne 1b; ret",
            "branch_store": "test %ecx,%ecx; je 1f; movl $1, (%rsi); 1: ret",
            "mid_instruction": "je 1f+1; 1: movl $1,%eax; ret",
            "outside": "jne read; ret",
            "byte_store": "sete (%rdi); ret",
            "shift_store": "shrl $1, (%rsi); ret",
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
        totals = json.loads(result)["tiers"]
        assert totals["Extracted"] == len(cases) and totals["ClosedForProperty"] == 5
        rows = [json.loads(line) for line in (out / "linked.jsonl").read_text().splitlines()]
        assert {tuple(row["symbols"]): row["exit"] for row in rows} == {
            ("alias_read", "read"): "return", ("transfer",): "direct_jump",
            ("select_value",): "return", ("split_path",): "conditional_graph",
            ("back_edge",): "conditional_graph"}
        bound = json.loads(result)["step_bound"]
        assert bound["tiers"]["Extracted"] == len(cases)
        assert bound["tiers"]["ClosedForProperty"] == 4 and bound["largest"] == 6
        steps = {row["symbols"][0]: row["steps"] for row in rows if "steps" in row}
        assert set(steps) == {"alias_read", "transfer", "select_value", "split_path"}
        assert steps["alias_read"] == 4 and steps["transfer"] == 2
        # Reverse the direction of the memory move, retaining the same length.
        image = elf.read_bytes()
        load = bytes.fromhex("488b4708")
        assert image.count(load) == 1
        elf.write_bytes(image.replace(load, bytes.fromhex("48894708")))
        changed = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", work / "changed"],
                                          cwd=ROOT, text=True)
        assert json.loads(changed)["tiers"]["ClosedForProperty"] == 4


if __name__ == "__main__":
    main()
