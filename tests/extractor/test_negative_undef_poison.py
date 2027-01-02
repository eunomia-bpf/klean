"""Negative soundness tests: `undef` and `poison` operands must stay
distinct in extraction, so the Lean semantics can give `undef` its zero
witness and defer `poison` instead of collapsing either into a constant or
a register. Each test pins the untampered emission next to the tampered
one, so a refusal is attributable to the tampering.

The `icmp` case pins the parser's `<unsupported>` placeholder: a literal
`0` first operand is not mistaken for a register, and `poison`/`undef` in
either operand position stays a `Val.poison`/`Val.undef` rather than a
constant.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeUndefPoisonOperands(unittest.TestCase):
    def test_binop_keeps_undef_and_poison_separate(self):
        # `undef` stays `Val.undef` (word 0 in Lean), `poison` stays
        # `Val.poison` (deferred), in either operand position.
        self.assertIn("Instr.binop (BinOp.add) { nsw := false, nuw := false, exact := false } 32 Val.undef (Val.int 32 (1))",
                      emit("%r = add i32 undef, i32 1"))
        self.assertIn("Instr.binop (BinOp.add) { nsw := false, nuw := false, exact := false } 32 (Val.reg \"a\") Val.undef",
                      emit("%r = add i32 %a, undef"))
        self.assertIn("Instr.binop (BinOp.add) { nsw := false, nuw := false, exact := false } 32 Val.poison (Val.int 32 (1))",
                      emit("%r = add i32 poison, i32 1"))
        self.assertIn("Instr.binop (BinOp.add) { nsw := false, nuw := false, exact := false } 32 (Val.reg \"a\") Val.poison",
                      emit("%r = add i32 %a, poison"))

    def test_icmp_literal_zero_first_operand_is_not_a_register(self):
        # A literal `0` as the first operand is a constant, not a
        # `<unsupported>` register: the second operand is the register.
        self.assertIn('Instr.icmp (IcmpPred.eq) 32 (Val.int 32 (0)) (Val.reg "a")',
                      emit("%r = icmp eq i32 0, %a"))
        self.assertIn('Instr.icmp (IcmpPred.eq) 32 (Val.reg "a") (Val.int 32 (0))',
                      emit("%r = icmp eq i32 %a, 0"))

    def test_icmp_keeps_poison_and_undef_in_either_position(self):
        # `poison` and `undef` in either operand stay `Val.poison` /
        # `Val.undef`, so the Lean `icmp` defers to poison or takes the
        # zero witness respectively.
        self.assertIn('Instr.icmp (IcmpPred.eq) 32 Val.poison (Val.reg "a")',
                      emit("%r = icmp eq i32 poison, %a"))
        self.assertIn('Instr.icmp (IcmpPred.eq) 32 (Val.reg "a") Val.poison',
                      emit("%r = icmp eq i32 %a, poison"))
        self.assertIn('Instr.icmp (IcmpPred.eq) 32 Val.undef (Val.reg "a")',
                      emit("%r = icmp eq i32 undef, %a"))
        self.assertIn('Instr.icmp (IcmpPred.eq) 32 (Val.reg "a") Val.undef',
                      emit("%r = icmp eq i32 %a, undef"))

    def test_load_keeps_undef_and_poison_addresses(self):
        # A load from `undef` or `poison` keeps that address kind, so the
        # Lean `load` rejects the address instead of reading word 0.
        self.assertIn("Instr.load (Ty.i 32) Val.undef 0",
                      emit("%r = load i32, ptr undef"))
        self.assertIn("Instr.load (Ty.i 32) Val.poison 0",
                      emit("%r = load i32, ptr poison"))
        self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0',
                      emit("%r = load i32, ptr %p"))

    def test_gep_keeps_undef_and_poison_base_and_index(self):
        # An `undef` base stays `Val.undef` and a `poison` index stays
        # `Val.poison`; neither is guessed into a concrete address.
        self.assertIn('Instr.gep (Ty.i 32) Val.undef [{ ty := (Ty.i 64), value := (Val.int 64 (0)) }]',
                      emit("%p = getelementptr inbounds i32, ptr undef, i64 0"))
        self.assertIn('Instr.gep (Ty.i 32) (Val.reg "q") [{ ty := (Ty.i 64), value := Val.undef }]',
                      emit("%p = getelementptr inbounds i32, ptr %q, i64 undef"))
        self.assertIn('Instr.gep (Ty.i 32) Val.poison [{ ty := (Ty.i 64), value := (Val.int 64 (0)) }]',
                      emit("%p = getelementptr inbounds i32, ptr poison, i64 0"))

    def test_call_keeps_undef_and_poison_arguments(self):
        # An `undef` or `poison` argument stays that kind, so an external
        # call still has no oracle entry and an intrinsic still sees the
        # poison instead of a zero.
        self.assertIn('Instr.call { callee := Callee.fn "ext", args := [Val.undef], ret := some (Ty.i 32) }',
                      emit("%r = call i32 @ext(i32 undef)"))
        self.assertIn('Instr.call { callee := Callee.fn "ext", args := [Val.poison], ret := some (Ty.i 32) }',
                      emit("%r = call i32 @ext(i32 poison)"))
        self.assertIn('Instr.call { callee := Callee.fn "llvm.ctpop.i32", args := [Val.undef], ret := some (Ty.i 32) }',
                      emit("%r = call i32 @llvm.ctpop.i32(i32 undef)"))
        self.assertIn('Instr.call { callee := Callee.fn "llvm.ctpop.i32", args := [Val.poison], ret := some (Ty.i 32) }',
                      emit("%r = call i32 @llvm.ctpop.i32(i32 poison)"))

    def test_cast_and_select_keep_undef_and_poison(self):
        # A `zext` of `undef`/`poison` and a `select` on `undef` keep
        # their kinds, so the Lean cast defers on poison and the select
        # takes the zero witness for `undef`.
        self.assertIn("Instr.zext 32 64 Val.undef",
                      emit("%r = zext i32 undef to i64"))
        self.assertIn("Instr.zext 32 64 Val.poison",
                      emit("%r = zext i32 poison to i64"))
        self.assertIn("Instr.select Val.undef (Ty.i 32) (Val.int 64 (1)) (Val.int 64 (2))",
                      emit("%r = select i1 undef, i32 1, i32 2"))

    def test_store_pointer_keeps_undef_and_poison(self):
        # A store through `undef` or `poison` keeps that pointer kind, so
        # the Lean `store` rejects the address instead of writing word 0.
        self.assertIn("Instr.store (Ty.i 32) Val.poison (Val.reg \"x\") 0",
                      emit("store i32 %x, ptr poison"))
        self.assertIn("Instr.store (Ty.i 32) Val.undef (Val.reg \"x\") 0",
                      emit("store i32 %x, ptr undef"))
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") (Val.reg "x") 0',
                      emit("store i32 %x, ptr %p"))

    def test_select_arms_keep_undef_and_poison(self):
        # `poison`/`undef` in either arm stay that kind, so the Lean
        # `select` defers on a poisoned chosen arm and takes the zero
        # witness for `undef` instead of collapsing either to a word.
        self.assertIn('Instr.select (Val.reg "c") (Ty.i 32) Val.poison (Val.int 64 (2))',
                      emit("%r = select i1 %c, i32 poison, i32 2"))
        self.assertIn('Instr.select (Val.reg "c") (Ty.i 32) (Val.int 64 (1)) Val.undef',
                      emit("%r = select i1 %c, i32 1, i32 undef"))

    def test_freeze_keeps_undef_and_poison(self):
        # A `freeze` of `undef`/`poison` keeps the kind, so the Lean
        # `freeze` resolves it through the choice witness instead of
        # reading a concrete value.
        self.assertIn("Instr.freeze (Ty.i 32) Val.poison",
                      emit("%r = freeze i32 poison"))
        self.assertIn("Instr.freeze (Ty.i 32) Val.undef",
                      emit("%r = freeze i32 undef"))
        self.assertIn('Instr.freeze (Ty.i 32) (Val.reg "a")',
                      emit("%r = freeze i32 %a"))

    def test_switch_selector_keeps_undef_and_poison_out(self):
        # A non-register `switch` selector is not a 64-bit dispatch value:
        # a poison selector degrades to `extram`, never a default branch.
        self.assertEqual(K.parse_one_insn("switch i32 poison, label %d []")["op"], "extram")


if __name__ == "__main__":
    unittest.main()
