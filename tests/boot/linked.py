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
            "flags": "cli; incq %gs:8(%rip); sti; popq %rax; sti; jmp read",
            "special": "cli; hlt; sti; rep movsb; cli; syscall",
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
        shadow = work / "shadow"
        checked = json.loads(subprocess.check_output(
            [SOLVE, "linked", "--shadow", elf, "--work-dir", shadow], cwd=ROOT, text=True))
        assert checked["tiers"]["Extracted"] == 6 and checked["tiers"]["ClosedForProperty"] == 3
        assert checked["closed_by_opcode"] == {"sti": 2, "cli": 1}
        assert checked["open_windows"] == {"successor": 3}
        spans = [json.loads(line) for line in (shadow / "shadow.jsonl").read_text().splitlines()]
        assert [row["op"] for row in spans] == ["cli", "sti", "sti"]
        assert spans[0]["bytes"] == "fa6548ff0508000000" and spans[1]["bytes"] == "fb58"
        # Reverse the direction of the memory move, retaining the same length.
        image = elf.read_bytes()
        load = bytes.fromhex("488b4708")
        assert image.count(load) == 1
        elf.write_bytes(image.replace(load, bytes.fromhex("48894708")))
        changed = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", work / "changed"],
                                          cwd=ROOT, text=True)
        assert json.loads(changed)["tiers"]["ClosedForProperty"] == 1


if __name__ == "__main__":
    main()
