"""Vector-lane instructions are refused, never lowered to a scalar or
pair operation: every operand shape of `extractelement`, `insertelement`
and `shufflevector` degrades to `Instr.extram`, and a whole function
containing one is rejected by the Lean kernel, while the scalar and
pair neighbours next to them keep their real instructions and run.
"""

from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


EXTRAM = 'Instr.extram "other" 0 Val.undef Val.undef'

# Every operand shape a lane instruction can take: keyword-free and
# `vector` forms, constant/register/`undef`/`poison` indices, scalable
# vectors, pointer lanes and out-of-range indices. A lane index is
# data-dependent, so no constant folding or shape special case may
# rescue any of them.
EXTRACTELEMENT = (
    "%r = extractelement <2 x i32> %v, i32 0",
    "%r = extractelement vector <2 x i32> %v, i32 0",
    "%r = extractelement <2 x i32> %v, i64 %idx",
    "%r = extractelement <2 x i32> %v, i32 %idx",
    "%r = extractelement <2 x i32> %v, i32 undef",
    "%r = extractelement <2 x i32> %v, i32 poison",
    "%r = extractelement <2 x i32> %v, i32 5",
    "%r = extractelement <vscale x 2 x i32> %v, i32 1",
    "%r = extractelement <2 x ptr> %v, i32 0",
    "%r = extractelement <4 x i8> %v, i32 3",
)

INSERTELEMENT = (
    "%r = insertelement <2 x i32> %v, i32 1, i32 0",
    "%r = insertelement vector <2 x i32> %v, i32 1, i32 0",
    "%r = insertelement <2 x i32> %v, i32 1, i32 %idx",
    "%r = insertelement <2 x i32> %v, i32 1, i32 undef",
    "%r = insertelement <2 x i32> %v, i32 1, i32 poison",
    "%r = insertelement <2 x i32> %v, i32 1, i32 5",
    "%r = insertelement <vscale x 4 x i8> %v, i8 1, i32 2",
    "%r = insertelement <2 x ptr> %v, ptr %p, i32 0",
)

SHUFFLEVECTOR = (
    "%r = shufflevector <2 x i32> %a, <2 x i32> %b, <2 x i32> zeroinitializer",
    "%r = shufflevector vector <2 x i32> %a, vector <2 x i32> %b, <2 x i32> undef",
    "%r = shufflevector <2 x i32> %a, <2 x i32> %b, <4 x i32> <i32 0, i32 1, i32 2, i32 3>",
    "%r = shufflevector <2 x i32> %a, undef, <2 x i32> <i32 0, i32 1>",
    "%r = shufflevector <2 x i32> %a, <2 x i32> %b, <2 x i32> poison",
    "%r = shufflevector <vscale x 2 x i32> %a, <vscale x 2 x i32> %b, <vscale x 2 x i32> zeroinitializer",
)


class NegativeVectorLanes(unittest.TestCase):
    def test_extractelement_all_shapes_are_extram(self):
        for line in EXTRACTELEMENT:
            with self.subTest(line=line):
                self.assertEqual(K.parse_one_insn(line)["op"], "extractelement")
                self.assertEqual(emit(line),
                                 '{ result := some "r", body := ' + EXTRAM + ' }')
                self.assertNotIn("Instr.extractvalue", emit(line))

    def test_insertelement_all_shapes_are_extram(self):
        for line in INSERTELEMENT:
            with self.subTest(line=line):
                self.assertEqual(K.parse_one_insn(line)["op"], "insertelement")
                self.assertEqual(emit(line),
                                 '{ result := some "r", body := ' + EXTRAM + ' }')
                self.assertNotIn("Instr.insertvalue", emit(line))

    def test_shufflevector_all_shapes_are_extram(self):
        for line in SHUFFLEVECTOR:
            with self.subTest(line=line):
                self.assertEqual(K.parse_one_insn(line)["op"], "shufflevector")
                self.assertEqual(emit(line),
                                 '{ result := some "r", body := ' + EXTRAM + ' }')
                self.assertNotIn("Instr.binop", emit(line))

    def test_scalar_and_pair_neighbours_still_emit(self):
        # Refusing the lane must not refuse the look-alike scalar and
        # pair member operations on the same shapes.
        self.assertIn("Instr.binop (BinOp.add)", emit("%r = add i32 %a, %b"))
        self.assertIn('Instr.extractvalue (Val.reg "p") 0',
                      emit("%r = extractvalue { i32, i32 } %p, 0"))
        self.assertIn('Instr.insertvalue (Val.reg "p")',
                      emit("%r = insertvalue { i32, i32 } %p, i32 1, 0"))

    def test_lane_function_is_rejected_by_the_kernel(self):
        # A lane instruction inside a whole function stops `runEntry`
        # outright, while the scalar neighbour with the same return
        # and arguments runs; the emitted bodies differ only in the
        # instruction.
        cases = (
            ("lane", "%r = extractelement <2 x i32> %v, i32 0", False),
            ("scalar", "%r = add i32 %a, %b", True),
        )
        out = StringIO()
        out.write("import Solver.Llvm.Semantics\nopen Klean.Llvm\n")
        for name, insn, runs in cases:
            text = (f"define i32 @{name}(i32 %a, i32 %b) {{\n"
                    f"  {insn}\n  ret i32 7\n}}\n")
            fn, = K.parse_ll(text)
            body = StringIO()
            K.emit_lean_fn(body, fn)
            out.write(body.getvalue().partition("\ndef asmSites_")[0] + "\n")
            call = f"runEntry fn_{name} 3 [1, 2, 3]"
            out.write(f"#guard {call} == some 7\n" if runs
                      else f"#guard ({call}).isNone\n")
        with tempfile.TemporaryDirectory() as work:
            source = Path(work) / "NegativeVectorLanes.lean"
            source.write_text(out.getvalue())
            run = subprocess.run(["lake", "env", "lean", "-j1",
                                  "-DwarningAsError=true", str(source)],
                                 cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
