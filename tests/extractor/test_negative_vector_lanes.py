"""Negative soundness tests for vector-lane operations: an
`extractelement`, `insertelement` or `shufflevector` must never be
lowered to a modeled lane read/write (`extractvalue`/`insertvalue`),
a scalar binop, or a memory access a checker could accept. Each
degrades to `Instr.extram` regardless of its operand shape — literal,
register, `poison`, `undef`, an out-of-arity tail, a scalably-vector
type, or a mixed shuffle mask — while the scalar and pair neighbours
next to it keep their real forms. The parse-level op is pinned too,
so a refusal is attributable to the emission, not to a parse that
already collapsed the shape.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


def op(line):
    return K.parse_one_insn(line)["op"]


class NegativeVectorLanes(unittest.TestCase):
    def test_extractelement_is_extram_not_a_pair_read(self):
        # Lane reads must not become `extractvalue`: the vector is not
        # a pair, and the index is a runtime value, not a static field.
        for line in ("%r = extractelement vector <2 x i32> %v, i32 0",
                     "%r = extractelement vector <2 x i32> %v, i32 %i",
                     "%r = extractelement vector <2 x i32> %v, i32 poison",
                     "%r = extractelement vector <2 x i32> %v, i32 undef",
                     "%r = extractelement vector <4 x i64> %v, i64 -1",
                     "%r = extractelement vector <vscale x 2 x i32> %v, i32 0"):
            with self.subTest(line=line):
                out = emit(line)
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
                self.assertNotIn("Instr.extractvalue", out)
                self.assertNotIn("Instr.binop", out)
        self.assertEqual(op("%r = extractelement vector <2 x i32> %v, i32 0"),
                         "extractelement")

    def test_insertelement_is_extram_not_a_pair_write(self):
        # Lane writes must not become `insertvalue`, whether the value
        # or the index is a literal, a register, or `poison`/`undef`.
        for line in ("%r = insertelement vector <2 x i32> %v, i32 1, i32 0",
                     "%r = insertelement vector <2 x i32> %v, i32 %x, i32 %i",
                     "%r = insertelement vector <2 x i32> %v, i32 poison, i32 0",
                     "%r = insertelement vector <2 x i32> %v, i32 1, i32 undef",
                     "%r = insertelement vector <2 x i32> %v, i32 1"):
            with self.subTest(line=line):
                out = emit(line)
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
                self.assertNotIn("Instr.insertvalue", out)
                self.assertNotIn("Instr.store", out)
        self.assertEqual(op("%r = insertelement vector <2 x i32> %v, i32 1, i32 0"),
                         "insertelement")

    def test_shufflevector_is_extram_not_a_scalar_or_memory_op(self):
        # A shuffle permutes packed lanes (and may mix two vectors or
        # drop lanes via `poison`): it has no scalar or memory lowering.
        for line in ("%r = shufflevector vector <2 x i32> %a, vector <2 x i32> %b, <2 x i32> zeroinitializer",
                     "%r = shufflevector vector <2 x i32> %a, vector <2 x i32> %a, <2 x i32> <i32 1, i32 0>",
                     "%r = shufflevector vector <2 x i32> %a, vector <2 x i32> %b, <2 x i32> <i32 0, i32 poison>",
                     "%r = shufflevector vector <vscale x 4 x i32> %a, vector <vscale x 4 x i32> %b, <vscale x 4 x i32> zeroinitializer",
                     "%r = shufflevector vector <2 x i32> %a, vector <2 x i32> %b, <2 x i32> <i32 0, i32 undef>"):
            with self.subTest(line=line):
                out = emit(line)
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
                self.assertNotIn("Instr.binop", out)
                self.assertNotIn("Instr.load", out)
                self.assertNotIn("Instr.store", out)
                self.assertNotIn("Instr.extractvalue", out)
                self.assertNotIn("Instr.insertvalue", out)
        self.assertEqual(op("%r = shufflevector vector <2 x i32> %a, vector <2 x i32> %b, <2 x i32> zeroinitializer"),
                         "shufflevector")

    def test_surplus_operands_do_not_reach_a_modeled_form(self):
        # A surplus operand must not be silently dropped to reach a
        # shorter modeled shape: an extra index still refuses.
        for line in ("%r = extractelement vector <2 x i32> %v, i32 %i, i32 0",
                     "%r = insertelement vector <2 x i32> %v, i32 1, i32 0, i32 0"):
            with self.subTest(line=line):
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', emit(line))

    def test_untampered_scalar_and_pair_neighbours_still_emit(self):
        # The refusals above are attributable to the lane family: a
        # scalar add, a pair `extractvalue`/`insertvalue` and a
        # scalar load next to them keep their real emissions.
        self.assertIn("Instr.binop (BinOp.add)", emit("%r = add i32 %a, i32 1"))
        self.assertIn('Instr.extractvalue (Val.reg "p") 0',
                      emit("%r = extractvalue { i64, i1 } %p, 0"))
        self.assertIn('Instr.insertvalue (Val.reg "p") (Val.int 64 (7)) 1',
                      emit("%r = insertvalue { i64, i1 } %p, i64 7, 1"))
        self.assertIn("Instr.load (Ty.i 32)", emit("%r = load i32, ptr %p"))


if __name__ == "__main__":
    unittest.main()
