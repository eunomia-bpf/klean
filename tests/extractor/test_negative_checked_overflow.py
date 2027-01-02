"""Negative soundness tests for `llvm.*.with.overflow` intrinsic lowering
that the pair-shape suite does not pin: the intrinsic name, the return
pair, the operand widths and the trailing attribute set must all agree
with the checked emission, or the call stays a plain `Instr.call` and
no checked pair exists for a checker to read a flag from. Each
rejection is paired with the untampered intrinsic, so a drop to a
plain call is attributable to the tamper, not to a wholesale refusal
of overflow intrinsics."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


def insn(line):
    return K.parse_one_insn(line)


class NegativeCheckedOverflowIdentity(unittest.TestCase):
    def test_only_add_sub_mul_signed_or_unsigned_are_checked(self):
        # `umax`/`umin`/`smax`/`smin` have no checked-overflow pair in
        # the model: they stay calls, never a checked add/sub/mul.
        for name in ("umax", "umin", "smax", "smin"):
            line = f"%r = call {{ i32, i1 }} @llvm.{name}.with.overflow.i32(i32 %a, i32 %b)"
            self.assertNotIn("Instr.checked", emit(line), name)
        # `ssub`/`uadd` are checked, with the signedness from the letter.
        # The three modelled arithmetics keep their signedness.
        self.assertIn("Instr.checked .add true 32",
                      emit("%r = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %a, i32 %b)"))
        self.assertIn("Instr.checked .sub false 32",
                      emit("%r = call { i32, i1 } @llvm.usub.with.overflow.i32(i32 %a, i32 %b)"))
        self.assertIn("Instr.checked .mul true 32",
                      emit("%r = call { i32, i1 } @llvm.smul.with.overflow.i32(i32 %a, i32 %b)"))

    def test_width_must_be_positive_and_match_operands(self):
        # `i0` has no width to overflow in, and an intrinsic width that
        # disagrees with the return pair or the operands is not
        # checked: both stay plain calls.
        for line in ("%r = call { i0, i1 } @llvm.uadd.with.overflow.i0(i0 %a, i0 %b)",
                     "%r = call { i32, i1 } @llvm.uadd.with.overflow.i128(i32 %a, i32 %b)"):
            self.assertNotIn("Instr.checked", emit(line), line)
        # An operand at another width than the intrinsic is not checked.
        self.assertNotIn("Instr.checked",
                         emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i64 %a, i64 %b)"))
        self.assertIn("Instr.checked .add false 64",
                      emit("%r = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %a, i64 %b)"))
        # An i128 intrinsic with a matching pair and operands is
        # checked at width 128, not refused as out of range.
        self.assertIn("Instr.checked .add false 128",
                      emit("%r = call { i128, i1 } @llvm.uadd.with.overflow.i128(i128 %a, i128 %b)"))

    def test_indirect_target_is_not_checked(self):
        # A register holding the intrinsic name is not the intrinsic:
        # the callee is indirect, so no checked pair is emitted.
        line = "%r = call { i32, i1 } %llvm.uadd.with.overflow.i32(i32 %a, i32 %b)"
        self.assertNotIn("Instr.checked", emit(line))
        self.assertIn("Callee.indirect", emit(line))

    def test_global_operands_are_not_checked(self):
        # A global address operand has no checked-pair reading: the
        # call stays a plain call rather than a checked pair.
        self.assertNotIn("Instr.checked",
                         emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 @g, i32 %b)"))
        self.assertIn("Instr.checked .add false 32",
                      emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 %b)"))


class NegativeCheckedOverflowArityAndAttributes(unittest.TestCase):
    def test_arity_must_be_two(self):
        # One or three operands cannot form a binary overflow pair.
        self.assertNotIn("Instr.checked",
                         emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a)"))
        self.assertNotIn("Instr.checked",
                         emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 %b, i32 %c)"))
        self.assertIn("Instr.checked .add false 32",
                      emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 %b)"))

    def test_non_attrgroup_trailing_attributes_refuse_checked(self):
        # A trailing non-attr-group attribute (`noundef`) makes the
        # call not a bare intrinsic: it stays a plain call.
        self.assertNotIn("Instr.checked",
                         emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 %b) noundef"))
        # An attr-group reference is still a bare intrinsic.
        self.assertIn("Instr.checked .add false 32",
                      emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 %b) #0"))

    def test_undef_operand_is_not_checked(self):
        # `undef` is not a definable operand: the call stays plain
        # rather than a checked pair whose flag could be read clean.
        self.assertNotIn("Instr.checked",
                         emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 undef)"))
        self.assertIn("Instr.checked .add false 32",
                      emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 %b)"))

    def test_constant_operands_keep_their_written_value(self):
        # A constant operand is checked, but the emission keeps the
        # written integer instead of masking it at emission time: the
        # Lean checker masks, so a masked emission would double-mask.
        out = emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 4294967296)")
        self.assertIn("Instr.checked .add false 32 (Val.reg \"a\") (Val.int 32 (4294967296))", out)
        out = emit("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 -1)")
        self.assertIn("(Val.int 32 (-1))", out)

    def test_checked_parse_records_signedness_and_width(self):
        # The parsed form records the sign and width, not just the
        # arithmetic: flipping the intrinsic letter flips the flag.
        self.assertEqual(insn("%r = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %a, i32 %b)")["checked"],
                         ("add", True, "32"))
        self.assertEqual(insn("%r = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %a, i32 %b)")["checked"],
                         ("add", False, "32"))
        self.assertIsNone(insn("%r = call { i32, i1 } @llvm.umax.with.overflow.i32(i32 %a, i32 %b)").get("checked"))


if __name__ == "__main__":
    unittest.main()
