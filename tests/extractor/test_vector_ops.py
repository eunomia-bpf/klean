"""Vector operations must not be evaluated as one scalar operation."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


NO_RESULT = 'Instr.freeze (Ty.i 1) (Val.reg "<vector>")'


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class VectorOperationTest(unittest.TestCase):
    def test_lanewise_operations_have_no_result(self):
        for line in (
                "%r = add <2 x i32> %a, %b",
                "%r = udiv exact <4 x i8> %a, %b",
                "%r = trunc <2 x i64> %a to <2 x i32>",
                "%r = zext <4 x i8> %a to <4 x i32>",
                "%r = sext <2 x i16> %a to <2 x i64>",
                "%r = select <2 x i1> %c, <2 x i32> %a, <2 x i32> %b",
                "%r = getelementptr i32, ptr %p, <2 x i64> %i",
                "%r = getelementptr i32, <2 x ptr> %p, i64 1"):
            with self.subTest(line=line):
                self.assertEqual(emit(line), f'{{ result := some "r", body := {NO_RESULT} }}')

    def test_scalar_operations_are_unchanged(self):
        for line, body in (
                ("%r = add i32 %a, %b", "Instr.binop"),
                ("%r = trunc i64 %a to i32", "Instr.trunc 64 32"),
                ("%r = select i1 %c, <2 x i32> %a, <2 x i32> %b", "Instr.select"),
                ("%r = getelementptr i32, ptr %p, i64 1", "Instr.gep")):
            with self.subTest(line=line):
                self.assertIn(body, emit(line))


if __name__ == "__main__":
    unittest.main()
