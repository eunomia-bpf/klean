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
        updates = {
            "mask": "lock orb $128, -8(%r12,%r9,4)",
            "count": "lock incl read(%rip)",
            "exchange": "lock xaddq %rdx, (%rax)",
            "compare": "lock cmpxchgq %r10, 32(%rbx)",
            "indexed": "lock btrq %rcx, (%rsi)",
            "immediate": "lock btsq $42, (%rsi)",
            "subtract": "lock subq $65537, 8(%rdi)",
        }
        cases = {
            **updates,
            "alias_base": "lock xaddq %rax, (%rax)",
            "alias_index": "lock xaddl %ecx, (%rax,%rcx,4)",
            "unlocked": "incl (%rdi)",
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
        report = json.loads(result)
        totals = report["tiers"]
        counts = report["locked"]["tiers"]
        assert counts["Extracted"] == len(updates) + 2
        assert counts["ClosedForProperty"] == len(updates)
        symbols = subprocess.check_output(["nm", elf], text=True)
        addresses = {name: int(pc, 16) for pc, _, name in
                     (line.split() for line in symbols.splitlines() if len(line.split()) == 3)}
        accepted = (out / "locked.jsonl").read_text().splitlines()
        assert {int(json.loads(row)["pc"], 16) for row in accepted} == {
            addresses[name] for name in updates}
        assert totals["Extracted"] == len(cases) and totals["ClosedForProperty"] == 2
        rows = [json.loads(line) for line in (out / "linked.jsonl").read_text().splitlines()]
        assert {row["exit"]: row["symbols"] for row in rows} == {
            "return": ["alias_read", "read"], "direct_jump": ["transfer"]}
        # Reverse the direction of the memory move, retaining the same length.
        image = elf.read_bytes()
        load = bytes.fromhex("488b4708")
        assert image.count(load) == 1
        # Dropping LOCK from the indexed operation must also remove its receipt.
        indexed = bytes.fromhex("f0480fb30e")
        assert image.count(indexed) == 1
        image = image.replace(indexed, b"\x90" + indexed[1:])
        elf.write_bytes(image.replace(load, bytes.fromhex("48894708")))
        changed = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", work / "changed"],
                                          cwd=ROOT, text=True)
        after = json.loads(changed)
        assert after["tiers"]["ClosedForProperty"] == 1
        assert after["locked"]["tiers"]["ClosedForProperty"] == len(updates) - 1


if __name__ == "__main__":
    main()
