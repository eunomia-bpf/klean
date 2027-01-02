"""Negative soundness tests for operand kinds the main negative suites do
not pin: a `with.overflow` call whose operands do not all match the
overload stays a plain call instead of a tracked pair, an `undef` /
`poison` / `undef` `alloca` count degrades to `extram` instead of an
allocation, `nsw`/`nuw` truncations and `nneg` extensions keep their
flags, a vector `select` is not a scalar `select`, and a `phi` without
brackets is `extram`. Each rejection is paired with the untampered
emission it was derived from."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeOverflowOperands(unittest.TestCase):
    def test_checked_call_requires_all_operand_kinds(self):
        # Signedness is read from the callee, not guessed.
        self.assertIn("Instr.checked .add false 32 (Val.int 32 (1)) (Val.int 32 (2))",
                      emit("%p = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 1, i32 2)"))
        self.assertIn("Instr.checked .add true 32 (Val.int 32 (1)) (Val.int 32 (2))",
                      emit("%p = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 1, i32 2)"))
        # `poison` is a permitted operand kind and keeps its kind.
        self.assertIn("Instr.checked .sub false 32 Val.poison (Val.int 32 (1))",
                      emit("%p = call { i32, i1 } @llvm.usub.with.overflow.i32(i32 poison, i32 1)"))

    def test_checked_call_with_undef_operand_is_plain_call(self):
        # `undef` is not in the checked operand grammar, so the call must
        # not become a tracked pair: the semantics has no pair to read.
        out = emit("%p = call { i32, i1 } @llvm.usub.with.overflow.i32(i32 undef, i32 1)")
        self.assertIn('Instr.call { callee := Callee.fn "llvm.usub.with.overflow.i32"', out)
        self.assertNotIn("Instr.checked", out)

    def test_checked_call_mismatched_width_or_arity_is_plain_call(self):
        for line in (
                "%p = call { i32, i1 } @llvm.uadd.with.overflow.i64(i32 1, i32 2)",
                "%p = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 1, i32 2, i32 3)",
                "%p = call { i64, i1 } @llvm.uadd.with.overflow.i32(i32 1, i32 2)"):
            out = emit(line)
            self.assertIn("Instr.call", out, line)
            self.assertNotIn("Instr.checked", out, line)


class NegativeAllocaCounts(unittest.TestCase):
    def test_alloca_count_kinds(self):
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 64 2))",
                      emit("%p = alloca i32, i64 2"))
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.reg \"n\"))",
                      emit("%p = alloca i32, i64 %n"))
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 64 (-1)))",
                      emit("%p = alloca i32, i64 -1"))

    def test_alloca_poison_or_undef_count_is_extram(self):
        # A poison/undef count is not a concrete size: the instruction
        # must not allocate with a guessed count.
        for line in ("%p = alloca i32, i64 poison", "%p = alloca i32, i64 undef"):
            out = emit(line)
            self.assertIn('Instr.extram "unresolved alloca count" 0 Val.undef Val.undef', out, line)
            self.assertNotIn("Instr.alloca", out, line)


class NegativeCastFlags(unittest.TestCase):
    def test_trunc_flags_are_kept(self):
        self.assertIn('Instr.trunc 32 8 (Val.reg "x") { nsw := true }',
                      emit("%t = trunc nsw i32 %x to i8"))
        self.assertIn('Instr.trunc 32 8 (Val.reg "x") { nsw := true, nuw := true }',
                      emit("%t = trunc nuw nsw i32 %x to i8"))
        self.assertIn("Instr.trunc 32 8 (Val.int 32 (300)) { nuw := true }",
                      emit("%t = trunc nuw i32 300 to i8"))

    def test_nneg_zext_and_plain_zext(self):
        self.assertIn('Instr.zext 8 32 (Val.reg "x") true',
                      emit("%t = zext nneg i8 %x to i32"))
        self.assertIn('Instr.zext 8 32 (Val.reg "x")',
                      emit("%t = zext i8 %x to i32"))

    def test_samesign_and_plain_icmp(self):
        self.assertIn('Instr.icmpSameSign (IcmpPred.slt) 32 Val.poison (Val.reg "b")',
                      emit("%c = icmp samesign slt i32 poison, %b"))
        self.assertIn('Instr.icmpSameSign (IcmpPred.slt) 32 (Val.reg "a") Val.undef',
                      emit("%c = icmp samesign slt i32 %a, undef"))
        self.assertIn('Instr.icmp (IcmpPred.ne) 32 (Val.int 32 1) (Val.int 32 0)',
                      emit("%c = icmp ne i32 true, false"))

    def test_vector_select_is_not_scalar_select(self):
        out = emit("%s = select <2 x i1> <i1 true, i1 false>, "
                   "<2 x i32> <i32 1, i32 2>, <2 x i32> <i32 3, i32 4>")
        self.assertNotIn("Instr.select", out)
        self.assertIn("Instr.select (Val.reg \"c\") (Ty.i 32) (Val.reg \"a\") (Val.reg \"b\")",
                      emit("%s = select i1 %c, i32 %a, i32 %b"))
        self.assertIn("Instr.select Val.poison (Ty.i 32) (Val.int 64 (1)) (Val.int 64 (2))",
                      emit("%s = select i1 poison, i32 1, i32 2"))

    def test_phi_without_brackets_is_extram(self):
        self.assertIn('Instr.extram "other" 0 Val.undef Val.undef',
                      emit("%p = phi i32 1, %entry"))
        self.assertIn('Instr.phi (Ty.i 32) [((Val.int 64 (42)), "entry")]',
                      emit("%p = phi i32 [ 42, %entry ]"))


if __name__ == "__main__":
    unittest.main()
