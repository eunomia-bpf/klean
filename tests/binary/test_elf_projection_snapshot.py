"""Bind projection receipts to the ELF bytes captured at replay start.

The caller's path is replaced after inventory and restored once Lean exits.
Replay must certify the captured image and report its digest, unchanged.
"""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import elf_projection


def assemble(work, name, value):
    source, elf = work / f"{name}.S", work / name
    source.write_text(
        ".text\n.globl one\n.type one,@function\n"
        f"one: mov ${value},%eax; ret\n.size one,.-one\n")
    subprocess.run(["gcc", "-nostdlib", "-no-pie", "-Wl,-e,one", source, "-o", elf],
                   check=True)
    return elf


def check(work):
    elf = assemble(work, "original", 7)
    other = assemble(work, "alternate", 9)
    original = elf.read_bytes()
    replacement = other.read_bytes()
    assert original != replacement
    digest = sha256(original).hexdigest()

    real_run = elf_projection.subprocess.run
    changed = []

    def swap_during_lean(*args, **kwargs):
        # Inventory and disassembly have already run against the caller's path.
        # Replace it just before Lean, and restore it as soon as Lean exits, so
        # the endpoint digest check sees the original bytes again.
        if kwargs.get("env", {}).get("KLEAN_ELF"):
            elf.write_bytes(replacement)
            changed.append(True)
        try:
            return real_run(*args, **kwargs)
        finally:
            if changed:
                elf.write_bytes(original)

    elf_projection.subprocess.run = swap_during_lean
    try:
        report = elf_projection.replay(elf)
    finally:
        elf_projection.subprocess.run = real_run

    assert changed
    assert elf.read_bytes() == original
    assert report["sha256"] == digest
    assert report["tiers"] == dict(Extracted=1, LocallyCertified=1,
                                   ConditionallyMachineVerified=1, ClosedForProperty=1)
    entry, = report["entries"]
    assert entry["symbols"] == ["one"]
    assert entry["boundary"]["kind"] == "ret"
    assert entry["boundary"]["value"] == 7
    assert entry["boundary"]["chunks"] == ["b807000000", "c3"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
