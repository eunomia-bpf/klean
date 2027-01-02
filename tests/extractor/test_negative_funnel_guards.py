"""Negative soundness tests at the extractor boundary for the gates
pinned in `tests/llvm/NegativeFunnelGuards.lean`: funnel shifts,
reversals, truncations, zero extensions, bit operations, comparisons,
and selects. Tampered widths, flags, operand counts, and constants
are preserved verbatim for the Lean `scalarTransfer` / `binary` /
`truncateValue` / `zext` checkers to reject, never masked, clamped,
dropped, or rewritten to an unflagged form. Each case is paired with
the untampered emission it was derived from."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeFunnelShiftEmission(unittest.TestCase):
    def test_funnel_call_shape_preserved(self):
        # The three operands and the declared width are kept in order,
        # so the Lean arity and count-wrap gates see the real call.
        self.assertIn(
            'Instr.call { callee := Callee.fn "llvm.fshl.i8", args := '
            '[(Val.int 8 (1)), (Val.int 8 (2)), (Val.int 8 (1))], '
            'ret := some (Ty.i 8) }',
            emit("%p = call i8 @llvm.fshl.i8(i8 1, i8 2, i8 1)"))
        self.assertIn(
            'Instr.call { callee := Callee.fn "llvm.fshr.i8", args := '
            '[(Val.int 8 (1)), (Val.int 8 (2)), (Val.int 8 (1))], '
            'ret := some (Ty.i 8) }',
            emit("%p = call i8 @llvm.fshr.i8(i8 1, i8 2, i8 1)"))
        # A missing count is kept as a two-argument call; the checker
        # rejects the arity instead of the extractor padding it.
        self.assertIn(
            'Instr.call { callee := Callee.fn "llvm.fshl.i8", args := '
            '[(Val.int 8 (1)), (Val.int 8 (2))], ret := some (Ty.i 8) }',
            emit("%p = call i8 @llvm.fshl.i8(i8 1, i8 2)"))


class NegativeReversalEmission(unittest.TestCase):
    def test_reversal_width_and_operand_preserved(self):
        # The declared width and the raw operand are kept, so a
        # byte-group reversal at i16 is not confused with i8.
        self.assertIn(
            'Instr.call { callee := Callee.fn "llvm.bitreverse.i16", '
            'args := [(Val.int 16 (4660))], ret := some (Ty.i 16) }',
            emit("%p = call i16 @llvm.bitreverse.i16(i16 4660)"))
        self.assertIn(
            'Instr.call { callee := Callee.fn "llvm.bswap.i16", '
            'args := [(Val.int 16 (4660))], ret := some (Ty.i 16) }',
            emit("%p = call i16 @llvm.bswap.i16(i16 4660)"))
        # The invalid byte-swap width is still emitted as written;
        # rejecting it is the parse gate's job, not the extractor's.
        self.assertIn(
            'Instr.call { callee := Callee.fn "llvm.bswap.i8", '
            'args := [(Val.int 8 (171))], ret := some (Ty.i 8) }',
            emit("%p = call i8 @llvm.bswap.i8(i8 171)"))


class NegativeConversionEmission(unittest.TestCase):
    def test_trunc_flag_and_operands_preserved(self):
        # Flagged truncations keep the flag and both constants, so a
        # value past the destination width is not clamped away.
        self.assertIn(
            "Instr.trunc 32 8 (Val.int 32 (256)) { nuw := true }",
            emit("%p = trunc nuw i32 256 to i8"))
        self.assertIn(
            "Instr.trunc 32 8 (Val.int 32 (128)) { nsw := true }",
            emit("%p = trunc nsw i32 128 to i8"))
        self.assertIn(
            "Instr.trunc 32 8 (Val.int 32 (256))",
            emit("%p = trunc i32 256 to i8"))
        self.assertNotIn("{ nuw := true }", emit("%p = trunc i32 256 to i8"))

    def test_zext_operand_preserved_at_sign_bit(self):
        # 128 at i8 is at the sign bit; the extractor keeps it, so the
        # `nneg` transfer rejects rather than assuming nonnegativity.
        self.assertIn(
            "Instr.zext 8 32 (Val.int 8 (128))",
            emit("%p = zext i8 128 to i32"))
        self.assertIn(
            "Instr.zext 8 32 (Val.int 8 (127))",
            emit("%p = zext i8 127 to i32"))


class NegativeBitOpAndCompareEmission(unittest.TestCase):
    def test_bitop_operands_preserved(self):
        # Mask-sensitive bit ops keep both constants verbatim.
        self.assertIn(
            "Instr.binop (BinOp.and) { nsw := false, nuw := false, "
            "exact := false } 8 (Val.int 8 (8)) (Val.int 8 (1))",
            emit("%p = and i8 8, 1"))
        self.assertIn(
            "Instr.binop (BinOp.xor) { nsw := false, nuw := false, "
            "exact := false } 8 (Val.int 8 (8)) (Val.int 8 (1))",
            emit("%p = xor i8 8, 1"))

    def test_compare_and_select_preserved(self):
        self.assertIn(
            "Instr.icmp (IcmpPred.ult) 8 (Val.int 8 (1)) (Val.int 8 (4))",
            emit("%p = icmp ult i8 1, 4"))
        self.assertIn(
            "Instr.select (Val.int 1 (1)) (Ty.i 8) (Val.int 64 (1)) "
            "(Val.int 64 (2))",
            emit("%p = select i1 1, i8 1, 2"))


if __name__ == "__main__":
    unittest.main()
