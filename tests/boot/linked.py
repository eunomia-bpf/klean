"""Exercise linked replay on assembled ranges, including aliases and rejected stores."""
import json
from pathlib import Path
import struct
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
            for name, body in cases.items()) + ".globl alias_read\n.set alias_read,read\n"
            ".data\n.balign 8\n.quad read, alias_read, write, 0\n")
        subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,read", source, "-o", elf],
                       check=True)
        out = work / "result"
        result = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", out],
                                         cwd=ROOT, text=True)
        pointers = json.loads(result)["pointers"]
        assert pointers["landing"] == dict(Extracted=3, LocallyCertified=2,
                                          ConditionallyMachineVerified=2, ClosedForProperty=2)
        assert pointers["missed"] == {"no_landing": 1}
        assert pointers["write_exclusion"] == pointers["landing"]
        assert pointers["complete_targets"] == pointers["targets"] == 1
        totals = json.loads(result)["tiers"]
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
        after = json.loads(changed)["pointers"]
        assert after["landing"] == pointers["landing"]
        assert after["write_exclusion"]["ClosedForProperty"] == 0

        # The original receipt must reject changes in code, slot or symbol extent.
        def rejected():
            stale = subprocess.run(["lake", "env", "lean", out / "Pointers.lean"],
                                   cwd=ROOT, stdout=subprocess.PIPE, text=True)
            assert stale.returncode and "decide" in stale.stdout, stale.stdout

        rejected()
        pc = int(next(r["pc"] for r in rows if r["exit"] == "return"), 16).to_bytes(8, "little")
        sections = subprocess.check_output(["objdump", "-h", elf], text=True)
        off = next(int(line.split()[5], 16) for line in sections.splitlines()
                   if line.split()[1:2] == [".data"])
        assert image[off:off+16] == pc * 2
        elf.write_bytes(image[:off] + bytes(8) + image[off+8:])
        rejected()

        pointer = json.loads((out / "pointers.jsonl").read_text().splitlines()[0])
        shoff, = struct.unpack_from("<Q", image, 40)
        stride, = struct.unpack_from("<H", image, 58)
        table, = struct.unpack_from("<Q", image, shoff + pointer["table"] * stride + 24)
        size = table + pointer["symbol"] * 24 + 16
        elf.write_bytes(image[:size] + bytes(8) + image[size+8:])
        rejected()


if __name__ == "__main__":
    main()
