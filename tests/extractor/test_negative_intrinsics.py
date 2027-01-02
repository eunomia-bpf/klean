"""Negative soundness tests for scalar intrinsic calls that the other
negative suites do not pin: the extractor must keep the intrinsic name,
its declared width, and the exact argument list verbatim, so the Lean
`ScalarOp` checker can reject a tampered flag, a surplus or missing
operand, or a poisoned flag instead of the extractor silently fixing it
up. Each tampered form is paired with the untampered emission.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeScalarIntrinsics(unittest.TestCase):
    def test_ctlz_flag_stays_a_distinct_i1_value(self):
        # `true`/`false` flags stay `Val.int 1 1` / `Val.int 1 0`, and a
        # `poison` or `undef` flag stays that kind: the Lean checker
        # poisons a zero operand under `is_nonzero` and rejects a
        # poison flag, instead of the extractor defaulting either to 0.
        self.assertIn('Instr.call { callee := Callee.fn "llvm.ctlz.i8", '
                      'args := [(Val.int 8 (0)), (Val.int 1 1)], ret := some (Ty.i 8) }',
                      emit("%r = call i8 @llvm.ctlz.i8(i8 0, i1 true)"))
        self.assertIn('Instr.call { callee := Callee.fn "llvm.ctlz.i8", '
                      'args := [(Val.int 8 (0)), (Val.int 1 0)], ret := some (Ty.i 8) }',
                      emit("%r = call i8 @llvm.ctlz.i8(i8 0, i1 false)"))
        self.assertIn('Instr.call { callee := Callee.fn "llvm.ctlz.i8", '
                      'args := [(Val.int 8 (0)), Val.poison], ret := some (Ty.i 8) }',
                      emit("%r = call i8 @llvm.ctlz.i8(i8 0, i1 poison)"))
        self.assertIn('Instr.call { callee := Callee.fn "llvm.ctlz.i8", '
                      'args := [(Val.int 8 (0)), Val.undef], ret := some (Ty.i 8) }',
                      emit("%r = call i8 @llvm.ctlz.i8(i8 0, i1 undef)"))

    def test_intrinsic_arity_is_preserved(self):
        # A missing funnel-shift count and a surplus saturating operand
        # are emitted with exactly the arguments written: the Lean
        # checker rejects both arities instead of the extractor
        # truncating or padding the list.
        self.assertIn('Instr.call { callee := Callee.fn "llvm.fshl.i32", '
                      'args := [(Val.int 32 (1)), (Val.int 32 (2)), (Val.int 32 (3))], '
                      'ret := some (Ty.i 32) }',
                      emit("%r = call i32 @llvm.fshl.i32(i32 1, i32 2, i32 3)"))
        self.assertIn('Instr.call { callee := Callee.fn "llvm.fshl.i32", '
                      'args := [(Val.int 32 (1)), (Val.int 32 (2))], '
                      'ret := some (Ty.i 32) }',
                      emit("%r = call i32 @llvm.fshl.i32(i32 1, i32 2)"))
        self.assertIn('Instr.call { callee := Callee.fn "llvm.uadd.sat.i8", '
                      'args := [(Val.int 8 (200)), (Val.int 8 (100)), (Val.int 8 (1))], '
                      'ret := some (Ty.i 8) }',
                      emit("%r = call i8 @llvm.uadd.sat.i8(i8 200, i8 100, i8 1)"))
        self.assertIn('Instr.call { callee := Callee.fn "llvm.uadd.sat.i8", '
                      'args := [(Val.int 8 (200)), (Val.int 8 (100))], '
                      'ret := some (Ty.i 8) }',
                      emit("%r = call i8 @llvm.uadd.sat.i8(i8 200, i8 100)"))

    def test_intrinsic_name_and_width_are_not_rewritten(self):
        # The callee name and the return width come from the call as
        # written: a non-byte-multiple `bswap` width and a saturating
        # name keep their spelling, so the Lean parser rejects the
        # former instead of the extractor rounding the width up.
        self.assertIn('Instr.call { callee := Callee.fn "llvm.bswap.i16", '
                      'args := [(Val.int 16 (4660))], ret := some (Ty.i 16) }',
                      emit("%r = call i16 @llvm.bswap.i16(i16 4660)"))
        self.assertIn('Instr.call { callee := Callee.fn "llvm.bswap.i7", '
                      'args := [(Val.int 7 (85))], ret := some (Ty.i 7) }',
                      emit("%r = call i7 @llvm.bswap.i7(i7 85)"))
        # An operand past its declared width is read at that width, so
        # the checker sees the masked word it will actually compare.
        self.assertIn('Instr.call { callee := Callee.fn "llvm.umin.i8", '
                      'args := [(Val.int 8 (0)), (Val.int 8 (1))], ret := some (Ty.i 8) }',
                      emit("%r = call i8 @llvm.umin.i8(i8 256, i8 1)"))
        self.assertIn('Instr.call { callee := Callee.fn "llvm.abs.i8", '
                      'args := [(Val.int 8 (128)), (Val.int 1 1)], ret := some (Ty.i 8) }',
                      emit("%r = call i8 @llvm.abs.i8(i8 -128, i1 true)"))


if __name__ == "__main__":
    unittest.main()
