"""Accesses the evaluator cannot size must not become 8-byte pointer accesses."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class AccessTypeTest(unittest.TestCase):
    def test_unsized_accesses_have_no_result(self):
        for line in (
                "store float %v, ptr %p, align 4",
                "store <4 x i32> %v, ptr %p, align 16",
                "store { i64, i64 } %v, ptr %p, align 8",
                "%r = load double, ptr %p, align 8",
                "%r = load volatile [2 x i64], ptr %p, align 8",
                "%r = load <2 x ptr>, ptr %p, align 16",
                "%r = load ptr addrspace(270), ptr %p, align 4",
                "%r = getelementptr inbounds float, ptr %p, i64 1",
                "%r = getelementptr <4 x i32>, ptr %p, i64 1"):
            with self.subTest(line=line):
                self.assertIn(K.UNSIZED, emit(line))
                self.assertNotIn("Ty.ptr", emit(line))

    def test_sized_accesses_are_unchanged(self):
        for line, body in (
                ("%r = load i32, ptr %p, align 4", "Instr.load (Ty.i 32)"),
                ("%r = load volatile i8, ptr %p, align 1", "Instr.load (Ty.i 8)"),
                ("%r = load ptr, ptr %p, align 8", "Instr.load Ty.ptr"),
                ("store i16 %v, ptr %p, align 2", "Instr.store (Ty.i 16)"),
                ("store ptr %v, ptr %p, align 8", "Instr.store Ty.ptr"),
                ("%r = getelementptr i32, ptr %p, i64 1", "Instr.gep (Ty.i 32)")):
            with self.subTest(line=line):
                self.assertIn(body, emit(line))
                self.assertNotIn(K.UNSIZED, emit(line))


if __name__ == "__main__":
    unittest.main()
