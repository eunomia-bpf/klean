"""Structured x86-64 bytes and the LLVM-to-certificate boundary."""
import ast
from pathlib import Path
import sys
import unittest

import capstone as cs
from capstone import x86

ISA = Path(__file__).resolve().parents[2] / "solver" / "isa"
sys.path.insert(0, str(ISA))
import capstone_decode as decoder


class DecodeTest(unittest.TestCase):
    def test_locked_cmpxchg(self):
        insn = decoder.decode_one(bytes.fromhex("f0 48 0f b1 0e"))
        self.assertEqual(insn.id, x86.X86_INS_CMPXCHG)
        self.assertEqual(insn.prefix[0], x86.X86_PREFIX_LOCK)
        self.assertEqual(decoder.classify(insn), "lock")
        src, dst = insn.operands
        self.assertEqual((src.type, src.reg), (x86.X86_OP_REG, x86.X86_REG_RCX))
        self.assertEqual((dst.type, dst.mem.base, dst.size), (x86.X86_OP_MEM, x86.X86_REG_RSI, 8))

    def test_segments_and_effective_address(self):
        for prefix, segment, name in [(0x65, x86.X86_REG_GS, "gs"), (0x64, x86.X86_REG_FS, "fs")]:
            with self.subTest(name=name):
                insn = decoder.decode_one(bytes([prefix]) + bytes.fromhex("48 ff 44 8e f8"))
                self.assertEqual(insn.id, x86.X86_INS_INC)
                self.assertEqual(insn.prefix[1], prefix)
                self.assertEqual(decoder.classify(insn), name)
                mem = insn.operands[0].mem
                self.assertEqual((mem.segment, mem.base, mem.index, mem.scale, mem.disp),
                                 (segment, x86.X86_REG_RSI, x86.X86_REG_RCX, 4, -8))

    def test_bit_operations(self):
        for code, opcode in [("f0 0f ba 2e 08", x86.X86_INS_BTS), ("f0 0f ba 36 08", x86.X86_INS_BTR)]:
            insn = decoder.decode_one(bytes.fromhex(code))
            self.assertEqual(insn.id, opcode)
            self.assertEqual(decoder.classify(insn), "lock")
            immediate, address = insn.operands
            self.assertEqual((immediate.type, immediate.imm), (x86.X86_OP_IMM, 8))
            self.assertEqual(address.mem.base, x86.X86_REG_RSI)

    def test_trap_pause_and_padding(self):
        items = decoder.decode(bytes.fromhex("0f0b f390 90 6690 0f1f440000"), 0x1000)
        self.assertEqual([i.id for i in items],
                         [x86.X86_INS_UD2, x86.X86_INS_PAUSE] + [x86.X86_INS_NOP] * 3)
        self.assertEqual([i.size for i in items], [2, 2, 1, 2, 5])
        self.assertEqual(items[-1].address, 0x1007)
        self.assertEqual([decoder.classify(i) for i in items], ["ud2", "pause", "nop", "nop", "nop"])

    def test_string_prefix_and_implicit_destination(self):
        for code, opcode, asm in [
                ("f3a4", x86.X86_INS_MOVSB, "rep movsb (%rsi), %es:(%rdi)"),
                ("f3aa", x86.X86_INS_STOSB, "rep stosb %al, %es:(%rdi)")]:
            data = bytes.fromhex(code)
            insn = decoder.decode_one(data)
            self.assertEqual(insn.id, opcode)
            self.assertEqual(insn.prefix[0], x86.X86_PREFIX_REP)
            self.assertEqual(decoder.classify(insn), "rep")
            self.assertEqual(insn.operands[-1].mem.base, x86.X86_REG_RDI)
            decoder.check_encoding(asm, data)

    def test_privileged(self):
        for code, opcode in [("0f32", x86.X86_INS_RDMSR), ("0f30", x86.X86_INS_WRMSR),
                             ("fa", x86.X86_INS_CLI), ("fb", x86.X86_INS_STI), ("f4", x86.X86_INS_HLT)]:
            insn = decoder.decode_one(bytes.fromhex(code))
            self.assertEqual(insn.id, opcode)
            self.assertEqual(decoder.classify(insn), "privileged")

    def test_relative_transfers(self):
        for code, group, family, delta in [
                ("ebfe", cs.CS_GRP_JUMP, "jump", -2), ("7510", cs.CS_GRP_JUMP, "jump", 16),
                ("e810000000", cs.CS_GRP_CALL, "call", 16)]:
            insn = decoder.decode_one(bytes.fromhex(code), 0x4000)
            self.assertIn(group, insn.groups)
            self.assertIn(cs.CS_GRP_BRANCH_RELATIVE, insn.groups)
            self.assertEqual(decoder.classify(insn), family)
            self.assertEqual(insn.operands[0].imm, insn.address + insn.size + delta)

    def test_llvm_object_and_relocations(self):
        for asm, code in [("lock cmpxchgq %rcx, (%rsi)", "f0480fb10e"),
                          ("incq %gs:(%rsi)", "6548ff06"), ("pause", "f390")]:
            data = decoder.assemble(asm)
            self.assertEqual(data, bytes.fromhex(code))
            decoder.check_encoding(asm, data)
        with self.assertRaises(ValueError):
            decoder.assemble("callq unresolved")

    def test_reject_partial_extra_and_mismatched_input(self):
        for code in ("", "0f", "900f", "9090", "f0"):
            with self.subTest(code=code), self.assertRaises(ValueError):
                decoder.decode_one(bytes.fromhex(code))
        for asm, code in [("incq %gs:(%rsi)", "6448ff06"), ("nop", "f390"),
                          ("serialize", "0f01e890"), ("invlpgb", "0f01ff")]:
            with self.subTest(asm=asm), self.assertRaises(ValueError):
                decoder.check_encoding(asm, bytes.fromhex(code))

    def test_zero_regex_imports_and_calls(self):
        for name in ("capstone_decode.py", "discharge.py", "templates.py"):
            tree = ast.parse((ISA / name).read_text())
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    self.assertNotIn("re", [alias.name for alias in node.names], name)
                if isinstance(node, ast.ImportFrom):
                    self.assertNotEqual(node.module, "re", name)
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                    receiver = node.func.value
                    if isinstance(receiver, ast.Name):
                        self.assertNotEqual(receiver.id, "re", name)


if __name__ == "__main__":
    unittest.main()
