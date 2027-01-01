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
        transfers = []
        expected = []
        for suffix, width, reg in (("b", 1, "%al"), ("w", 2, "%ax"), ("l", 4, "%eax")):
            for operand, port in (("%dx", "dx"), ("$255", 255)):
                transfers.extend([f"in{suffix} {operand}, {reg}", f"out{suffix} {reg}, {operand}"])
                expected.extend([("input", width, port), ("output", width, port)])
        cases = {
            "ports": "; ".join(transfers),
            "read": "endbr64; movq 8(%rdi), %rax; addq $1, %rax; ret",
            "transfer": "leaq 8(%rdi), %rsi; jmp read",
            "select_value": ("movzbl 8(%rdi,%r12,2), %eax; shrl $2, %eax; "
                             "cmpq $0, (%rsi); cmovne %edx, %eax; sete %cl; ret"),
            "split_path": ("endbr64; testq %rdi, %rdi; je 1f; movslq (%rdi), %rax; "
                           "ret; 1: xor %eax,%eax; ret"),
            "back_edge": "endbr64; 1: dec %ecx; jne 1b; ret",
            "branch_store": "endbr64; test %ecx,%ecx; je 1f; movl $1, (%rsi); 1: ret",
            "mid_instruction": "je 1f+1; 1: movl $1,%eax; ret",
            "outside": "jne read; ret",
            "byte_store": "sete (%rdi); ret",
            "shift_store": "shrl $1, (%rsi); ret",
            "write": "movq %rax, 8(%rdi); ret",
            "early": "ret; ret",
            "nested": "call read; ret",
            "flags": "cli; incq %gs:8(%rip); sti; popq %rax; sti; jmp read",
            "special": "cli; hlt; sti; rep movsb; cli; syscall",
            "unfinished": "xorl %eax, %eax",
        }
        source.write_text(".text\n.globl read\n" + "".join(
            f".type {name},@function\n{name}: {body}\n.size {name},.-{name}\n"
            for name, body in cases.items()) + ".globl alias_read\n.set alias_read,read\n"
            ".data\n.balign 8\n.quad read, alias_read, write, split_path, back_edge, branch_store, 0\n")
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
        assert totals["Extracted"] == len(cases) and totals["ClosedForProperty"] == 5
        assert report["translated"]["tiers"]["Extracted"] == len(cases)
        assert report["translated"]["tiers"]["ClosedForProperty"] == 3
        physical = [json.loads(line) for line in (out / "translated.jsonl").read_text().splitlines()]
        assert len(physical) == 3
        for row in physical:
            assert int(row["physical"], 16) == int(row["pc"], 16) + delta
            assert image[row["offset"]:row["offset"] + row["size"]].hex() == row["bytes"]
        # A proposed physical address is part of the checked theorem.
        bad = work / "WrongAddress.lean"
        proof = (out / "TranslatedReplay.lean").read_text()
        pa = int(physical[0]["physical"], 16)
        bad.write_text(proof.replace(f" {pa} ", f" {pa + 1} ", 1))
        rejected_pa = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT,
                                     env=dict(os.environ, LEAN_PATH=str(out)),
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert rejected_pa.returncode and "false" in rejected_pa.stdout, rejected_pa.stdout
        pointers = report["pointers"]
        assert pointers["landing"] == dict(Extracted=6, LocallyCertified=5,
                                           ConditionallyMachineVerified=5, ClosedForProperty=5)
        assert pointers["missed"] == {"no_landing": 1}
        assert pointers["write_exclusion"]["ClosedForProperty"] == 4
        assert pointers["complete_targets"] == 3 and pointers["targets"] == 4
        assert pointers["exits"] == {"return": 2, "conditional_graph": 2}
        slots = [json.loads(line) for line in (out / "pointers.jsonl").read_text().splitlines()]
        assert {r["symbols"][0] for r in slots if r.get("exit") == "conditional_graph"} == {
            "split_path", "back_edge"}
        assert [r["symbols"] for r in slots if "widths" not in r] == [["branch_store"]]
        bound = pointers["step_bound"]
        assert bound["tiers"] == dict(Extracted=6, LocallyCertified=3,
                                      ConditionallyMachineVerified=3, ClosedForProperty=3)
        assert bound["largest"] == 7 and bound["targets"] == 2
        assert [r.get("steps") for r in slots] == [4, 4, 7, None, None]
        assert [r["bound_index"] for r in slots if "bound_theorem" in r] == [0, 1, 2]
        # A stable back edge cannot be given a bound by changing the report.
        forged = work / "WrongBound.lean"
        proof = (out / "Pointers.lean").read_text()
        forged.write_text(proof.replace("some 7, none, none]", "some 7, some 4, none]"))
        rejected_bound = subprocess.run(["lake", "env", "lean", forged], cwd=ROOT,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert rejected_bound.returncode and "decide" in rejected_bound.stdout, rejected_bound.stdout
        rows = [json.loads(line) for line in (out / "linked.jsonl").read_text().splitlines()]
        assert {tuple(row["symbols"]): row["exit"] for row in rows} == {
            ("alias_read", "read"): "return", ("transfer",): "direct_jump",
            ("select_value",): "return", ("split_path",): "conditional_graph",
            ("back_edge",): "conditional_graph"}
        report = json.loads(result)["ports"]
        assert report["layout_checked"] and set(report["tiers"].values()) == {len(expected)}
        ports = [json.loads(line) for line in (out / "ports.jsonl").read_text().splitlines()]
        assert [(r["direction"], r["width"], r["port"]) for r in ports] == expected
        shadow = work / "shadow"
        checked = json.loads(subprocess.check_output(
            [SOLVE, "linked", "--shadow", elf, "--work-dir", shadow], cwd=ROOT, text=True))
        assert checked["tiers"]["Extracted"] == 6 and checked["tiers"]["ClosedForProperty"] == 3
        assert checked["closed_by_opcode"] == {"sti": 2, "cli": 1}
        assert checked["open_windows"] == {"successor": 3}
        spans = [json.loads(line) for line in (shadow / "shadow.jsonl").read_text().splitlines()]
        assert [row["op"] for row in spans] == ["cli", "sti", "sti"]
        assert spans[0]["bytes"] == "fa6548ff0508000000" and spans[1]["bytes"] == "fb58"
        bound = json.loads(result)["step_bound"]
        assert bound["tiers"]["Extracted"] == len(cases)
        assert bound["tiers"]["ClosedForProperty"] == 4 and bound["largest"] == 7
        steps = {row["symbols"][0]: row["steps"] for row in rows if "steps" in row}
        assert set(steps) == {"alias_read", "transfer", "select_value", "split_path"}
        assert steps["alias_read"] == 4 and steps["transfer"] == 2
        # Reverse the direction of the memory move, retaining the same length.
        load = bytes.fromhex("488b4708")
        assert image.count(load) == 1
        # Replace one port instruction with a same-size NOP pair.
        pattern = bytes.fromhex("eceee4ffe6ff")
        assert image.count(pattern) == 1
        mutated = image.replace(pattern, bytes.fromhex("eceee4ff9090"))
        elf.write_bytes(mutated.replace(load, bytes.fromhex("48894708")))
        changed = subprocess.check_output([SOLVE, "linked", elf, "--work-dir", work / "changed"],
                                          cwd=ROOT, text=True)
        assert json.loads(changed)["tiers"]["ClosedForProperty"] == 4
        assert json.loads(changed)["translated"]["tiers"]["ClosedForProperty"] == 2
        assert json.loads(changed)["ports"]["tiers"]["ClosedForProperty"] == len(expected) - 1
        after = json.loads(changed)["pointers"]
        assert after["landing"] == pointers["landing"]
        assert after["write_exclusion"]["ClosedForProperty"] == 2
        assert after["exits"] == {"conditional_graph": 2}
        assert after["step_bound"]["tiers"]["ClosedForProperty"] == 1
        assert after["step_bound"]["targets"] == 1

        # The original receipt must reject changes in code, slot or symbol extent.
        def rejected():
            stale = subprocess.run(["lake", "env", "lean", out / "Pointers.lean"],
                                   cwd=ROOT, stdout=subprocess.PIPE, text=True)
            assert stale.returncode and "decide" in stale.stdout, stale.stdout

        rejected()
        # A different conditional edge leaves the landing and slot intact.
        loop = bytes.fromhex(next(r["bytes"] for r in slots if "back_edge" in r["symbols"]))
        assert image.count(loop) == 1 and loop[-3] == 0x75
        elf.write_bytes(image.replace(loop, loop[:-2] + bytes([0, loop[-1]])))
        rejected()
        pc = int(next(r["pc"] for r in rows if "read" in r["symbols"]), 16).to_bytes(8, "little")
        sections = subprocess.check_output(["objdump", "-h", elf], text=True)
        off = next(int(line.split()[5], 16) for line in sections.splitlines()
                   if line.split()[1:2] == [".data"])
        assert image[off:off+16] == pc * 2
        elf.write_bytes(image[:off] + bytes(8) + image[off+8:])
        rejected()

        pointer = slots[0]
        shoff, = struct.unpack_from("<Q", image, 40)
        stride, = struct.unpack_from("<H", image, 58)
        table, = struct.unpack_from("<Q", image, shoff + pointer["table"] * stride + 24)
        size = table + pointer["symbol"] * 24 + 16
        elf.write_bytes(image[:size] + bytes(8) + image[size+8:])
        rejected()


if __name__ == "__main__":
    main()
