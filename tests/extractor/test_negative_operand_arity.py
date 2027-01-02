"""Negative soundness tests for operand arity in `freeze`, casts and
aggregate member operations, which the other negative suites do not
pin: a surplus operand used to be dropped silently, a valueless
`freeze` emitted a placeholder register, and a surplus aggregate index
was truncated to the first index, each leaving an honest-looking
instruction the Lean checker would accept. Every rejection is paired
with the untampered form it was derived from."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def parse(body, decl="define i32 @f(i32 %x, i32 %y, ptr %p)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def first_insn(fn):
    return fn["blocks"][0][1][0]


class NegativeFreezeArity(unittest.TestCase):
    def test_surplus_operand_degrades_to_extram(self):
        fn = parse("  %v = freeze i32 %x, %y\n  ret i32 %v")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Instr.extram", emit(fn))

    def test_missing_operand_degrades_to_extram(self):
        fn = parse("  %v = freeze i32\n  ret i32 %v")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Instr.extram", emit(fn))

    def test_missing_type_and_operand_degrades_to_extram(self):
        fn = parse("  %v = freeze\n  ret i32 %v")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Instr.extram", emit(fn))

    def test_single_operand_stays_a_freeze(self):
        fn = parse("  %v = freeze i32 %x\n  ret i32 %v")
        self.assertEqual(first_insn(fn)["op"], "freeze")
        self.assertIn('Instr.freeze (Ty.i 32) (Val.reg "x")', emit(fn))


class NegativeCastArity(unittest.TestCase):
    def test_surplus_operand_degrades_to_extram(self):
        fn = parse("  %v = zext i32 %x to i64, i32 %y\n  ret i32 %v")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Instr.extram", emit(fn))

    def test_trailing_target_type_degrades_to_extram(self):
        # The greedy operand split used to keep the last `to` and emit
        # a cast to a different width than the first target named.
        fn = parse("  %v = zext i32 %x to i64 to i32\n  ret i32 %v")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Instr.extram", emit(fn))

    def test_surplus_trunc_operand_degrades_to_extram(self):
        fn = parse("  %v = trunc i32 %x to i8, i32 %y\n  ret i32 %v")
        self.assertEqual(first_insn(fn)["op"], "extram")
        self.assertIn("Instr.extram", emit(fn))

    def test_separator_inside_a_constant_expression(self):
        fn = parse("  %v = ptrtoint ptr inttoptr (i64 42 to ptr) to i64\n  ret i64 %v",
                   decl="define i64 @f()")
        self.assertIn("Instr.ptrtoint 64 (Val.int 64 (42))", emit(fn))

    def test_tab_separator_inside_a_constant_expression(self):
        fn = parse("  %v = ptrtoint ptr inttoptr (i64\t42 to ptr) to i64\n  ret i64 %v",
                   decl="define i64 @f()")
        self.assertIn("Instr.ptrtoint 64 (Val.int 64 (42))", emit(fn))

    def test_separator_inside_a_quoted_name(self):
        fn = parse('  %v = zext i32 %"a to b" to i64\n  ret i64 %v',
                   decl='define i64 @f(i32 %"a to b")')
        self.assertIn(r'Instr.zext 32 64 (Val.reg "\"a to b\"")', emit(fn))

    def test_tab_in_quoted_name_is_preserved_next_to_space_sibling(self):
        fn = parse('  %v = zext i32 %"a\tb" to i64\n  ret i64 %v',
                   decl='define i64 @f(i32 %"a\tb", i32 %"a b")')
        self.assertEqual(first_insn(fn)["v"], '%"a\tb"')
        emitted = emit(fn)
        self.assertIn("Instr.zext 32 64", emitted)
        cast = emitted.split("Instr.zext", 1)[1].split(" }]", 1)[0]
        self.assertIn("a\\tb", cast)
        self.assertNotIn("a b", cast)

    def test_tabs_outside_quoted_name_still_delimit_cast(self):
        fn = parse("  %v = zext i32 %x\tto\ti64\n  ret i64 %v",
                   decl="define i64 @f(i32 %x)")
        self.assertEqual(first_insn(fn)["op"], "zext")
        self.assertIn('Instr.zext 32 64 (Val.reg "x")', emit(fn))

    def test_single_operand_stays_a_cast(self):
        fn = parse("  %v = zext i32 %x to i64\n  ret i32 %v")
        self.assertEqual(first_insn(fn)["op"], "zext")
        self.assertIn('Instr.zext 32 64 (Val.reg "x")', emit(fn))
        fn = parse("  %v = trunc i32 %x to i8\n  ret i32 %v")
        self.assertEqual(first_insn(fn)["op"], "trunc")
        self.assertIn('Instr.trunc 32 8 (Val.reg "x")', emit(fn))


class NegativeAggregateArity(unittest.TestCase):
    def test_surplus_insertvalue_index_degrades_to_extram(self):
        # A second index used to be dropped, keeping the first index
        # and emitting an insert into the wrong member.
        fn = parse("  %v = insertvalue { i32, i32 } { i32 1, i32 2 }, i32 9, 0, 0\n"
                   "  ret i32 %v")
        # Untracked aggregates fail closed at emission: the surplus index
        # no longer truncates to an insert into the first member.
        out = emit(fn)
        self.assertIn("Instr.extram", out)
        self.assertNotIn("Instr.insertvalue", out)

    def test_surplus_extractvalue_index_degrades_to_extram(self):
        fn = parse("  %v = extractvalue { i32, i32 }, { i32 1, i32 2 }, 0, 0\n"
                   "  ret i32 %v")
        out = emit(fn)
        self.assertIn("Instr.extram", out)
        self.assertNotIn("Instr.extractvalue", out)

    def test_single_index_stays_an_insertvalue(self):
        fn = parse("  %v = insertvalue { i32, i32 } { i32 1, i32 2 }, i32 9, 0\n"
                   "  ret i32 %v")
        self.assertEqual(first_insn(fn)["op"], "insertvalue")
        self.assertEqual(first_insn(fn)["member"], 0)
        self.assertIn("Instr.insertvalue Val.undef Val.undef 0", emit(fn))


if __name__ == "__main__":
    unittest.main()
