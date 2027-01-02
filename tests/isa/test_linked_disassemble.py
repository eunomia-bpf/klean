"""Prefixed CALL spans must keep their first byte; prefixed PUSH must not
be admitted to allocation entries. Lean's checked decoder rejects both."""
import importlib.util
import sys
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
spec = importlib.util.spec_from_file_location("linked", ROOT / "solver/isa/linked.py")
linked = importlib.util.module_from_spec(spec)
spec.loader.exec_module(linked)


def build(source):
    work = Path(tempfile.mkdtemp())
    src, elf = work / "t.S", work / "t"
    src.write_text(source)
    subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,f", src, "-o", elf], check=True)
    return elf


class DisassembleTests(unittest.TestCase):
    def test_rex_addr32_call_keeps_first_byte(self):
        elf = build(".text\n.globl f\nf: .byte 0x48,0x67,0xe8,0x01,0x00,0x00,0x00\n ret\n")
        insns, _, _, _, calls, _ = linked.disassemble(elf)
        (addr,) = calls
        self.assertEqual(insns[addr], bytes([0x48, 0x67, 0xe8, 1, 0, 0, 0]))
        self.assertEqual(addr + len(insns[addr]), addr + 7)

    def test_addr32_push_not_an_entry(self):
        elf = build(".text\n.globl f\nf: .byte 0x67,0x50,0x48,0x83,0xec,0x08\n ret\n")
        entries = linked.disassemble(elf, entries_only=True)
        # Prefixed PUSH is rejected; the following SUB is a row but
        # replay_allocated still requires a save first, so no batch forms.
        self.assertEqual(sorted(v[1][0] for v in entries.values()), ["sub"])
        # Normal prologue is still admitted.
        elf2 = build(".text\n.globl f\nf: push %rax; sub $8,%rsp; ret\n")
        entries = linked.disassemble(elf2, entries_only=True)
        self.assertEqual(sorted(v[1] for v in entries.values()),
                         [["push", "%rax"], ["sub", "$0x8,%rsp"]])

    def test_callw_and_lock_call_not_calls(self):
        elf = build(".text\n.globl f\nf: .byte 0x66,0xe8,0x01,0x00,0x00,0x00\n ret\n"
                    ".globl g\ng: .byte 0xf0,0xe8,0x01,0x00,0x00,0x00\n ret\n")
        _, _, _, _, calls, _ = linked.disassemble(elf)
        self.assertEqual(calls, set())


if __name__ == "__main__":
    unittest.main()
