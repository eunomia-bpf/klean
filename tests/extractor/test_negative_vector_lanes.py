"""Negative soundness tests for vector-lane instructions: every
operand shape of `extractelement`, `insertelement` and
`shufflevector` must degrade to `Instr.extram "other" 0 Val.undef
Val.undef`, never to a modelled scalar op, aggregate op, or a
lanewise `freeze`, and the untampered scalar neighbours still emit
their real instructions, so a refusal is attributable to the
vector-lane family, not to a wholesale refusal of the shape.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeVectorLanes(unittest.TestCase):
    def test_extractelement_all_operand_shapes_are_extram(self):
        for line in ("%r = extractelement vector <2 x i32> %v, i32 0",
                     "%r = extractelement <4 x i32> %v, i64 2",
                     "%r = extractelement <4 x ptr> %v, i32 0",
                     "%r = extractelement <4 x float> %v, i32 0",
                     "%r = extractelement <vscale x 4 x i32> %v, i32 0",
                     "%r = extractelement <2 x i32> %v, i32 %k"):
            with self.subTest(line=line):
                body = emit(line)
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', body)
                self.assertNotIn("Instr.extractvalue", body)
                self.assertNotIn("Instr.freeze", body)
                self.assertNotIn("Instr.binop", body)

    def test_insertelement_all_operand_shapes_are_extram(self):
        for line in ("%r = insertelement vector <2 x i32> %v, i32 1, i32 0",
                     "%r = insertelement <4 x i32> %v, i32 9, i64 3",
                     "%r = insertelement <2 x i32> %v, i32 1, i32 %k",
                     "%r = insertelement <2 x float> %v, float 1.0, i32 1"):
            with self.subTest(line=line):
                body = emit(line)
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', body)
                self.assertNotIn("Instr.insertvalue", body)
                self.assertNotIn("Instr.freeze", body)
                self.assertNotIn("Instr.binop", body)

    def test_shufflevector_all_operand_shapes_are_extram(self):
        for line in ("%r = shufflevector vector <2 x i32> %a, vector <2 x i32> %b, <2 x i32> zeroinitializer",
                     "%r = shufflevector <2 x i32> %a, <2 x i32> %b, <2 x i32> <i32 0, i32 1>",
                     "%r = shufflevector <4 x i32> %a, <4 x i32> %b, <4 x i32> <i32 0, i32 1, i32 2, i32 3>"):
            with self.subTest(line=line):
                body = emit(line)
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', body)
                self.assertNotIn("Instr.freeze", body)
                self.assertNotIn("Instr.binop", body)
                self.assertNotIn("Instr.select", body)

    def test_scalar_neighbours_still_emit_real_instructions(self):
        # The untampered scalar neighbours emit their real instructions,
        # so the rejections above are attributable to the lane family.
        self.assertIn("Instr.binop (BinOp.add)", emit("%r = add i32 %a, %b"))
        self.assertIn("Instr.extractvalue", emit("%r = extractvalue { i32, i32 } %p, 0"))
        self.assertIn("Instr.insertvalue", emit("%r = insertvalue { i32, i32 } %p, i32 5, 1"))


if __name__ == "__main__":
    unittest.main()
