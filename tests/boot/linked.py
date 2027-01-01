"""Exercise linked replay on assembled ranges, including aliases and rejected stores."""
import json
import os
import struct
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
        # Put every load segment at a different physical address.
        image = bytearray(elf.read_bytes())
        off, = struct.unpack_from("<Q", image, 32)
        stride, count = struct.unpack_from("<HH", image, 54)
        delta = 1 << 32
        for i in range(count):
            pos = off + stride * i
            if struct.unpack_from("<I", image, pos)[0] == 1:
                va, = struct.unpack_from("<Q", image, pos + 16)
                struct.pack_into("<Q", image, pos + 24, va + delta)
        elf.write_bytes(image)
        out = work / "result"
        result = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", out],
                                         cwd=ROOT, text=True)
        report = json.loads(result)
        totals = report["tiers"]
        assert report["translated"]["tiers"] == totals
        physical = [json.loads(line) for line in (out / "translated.jsonl").read_text().splitlines()]
        assert len(physical) == 2
        for row in physical:
            assert int(row["physical"], 16) == int(row["pc"], 16) + delta
            assert image[row["offset"]:row["offset"] + row["size"]].hex() == row["bytes"]
        # A proposed physical address is part of the checked theorem.
        bad = work / "WrongAddress.lean"
        proof = (out / "TranslatedReplay.lean").read_text()
        pa = int(physical[0]["physical"], 16)
        bad.write_text(proof.replace(f" {pa} ", f" {pa + 1} ", 1))
        rejected = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT,
                                  env=dict(os.environ, LEAN_PATH=str(out)),
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert rejected.returncode and "false" in rejected.stdout, rejected.stdout
        assert totals["Extracted"] == len(cases) and totals["ClosedForProperty"] == 2
        rows = [json.loads(line) for line in (out / "linked.jsonl").read_text().splitlines()]
        assert {row["exit"]: row["symbols"] for row in rows} == {
            "return": ["alias_read", "read"], "direct_jump": ["transfer"]}
        # Reverse the direction of the memory move, retaining the same length.
        load = bytes.fromhex("488b4708")
        assert image.count(load) == 1
        elf.write_bytes(image.replace(load, bytes.fromhex("48894708")))
        changed = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", work / "changed"],
                                          cwd=ROOT, text=True)
        assert json.loads(changed)["tiers"]["ClosedForProperty"] == 1
        assert json.loads(changed)["translated"]["tiers"]["ClosedForProperty"] == 1


if __name__ == "__main__":
    main()
