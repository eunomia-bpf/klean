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

    def statement(self, line):
        return first_insn(parse(f"  {line}\n  ret i32 %x"))

    def test_attachment_in_the_index_position_is_extram(self):
        for line in ("%v = extractvalue { i32, i32 } zeroinitializer, !dbg",
                     "%v = insertvalue { i32, i32 } zeroinitializer, i32 9, !dbg",
                     "%v = extractvalue { i64, i1 } %p, !dbg"):
            with self.subTest(line=line):
                self.assertIn("Instr.extram", emit(parse(f"  {line}\n  ret i32 %x")))

    def test_incomplete_or_unread_insert_value_is_extram(self):
        for value, index in (("", 0), ("i64", 0), ("i1", 1), ("i32 %x", 0),
                             ("i64 %x", 1), ("i64 %x %y", 0), ("i1 true false", 1)):
            with self.subTest(value=value, index=index):
                line = f"%v = insertvalue {{ i64, i1 }} %p, {value}, {index}"
                self.assertEqual(self.statement(line)["op"], "extram")

    def test_whole_insert_values_stay_tracked(self):
        for value, index in (("i64 %x", 0), ("i64 -7", 0), ("i1 %x", 1), ("i1 true", 1)):
            with self.subTest(value=value, index=index):
                line = f"%v = insertvalue {{ i64, i1 }} %p, {value}, {index}"
                found = self.statement(line)
                self.assertEqual((found["op"], found["idx"]), ("insertvalue", index))

    def test_tab_separated_quoted_insert_value(self):
        # A tab between the field type and a quoted register name used to
        # leave the quoted name unread, emitting a placeholder register.
        body = ('  %p = call { i8, i1 } @llvm.uadd.with.overflow.i8(i8 1, i8 2)\n'
                '  %v = insertvalue { i8, i1 } %p, i1SEP%"a,b", 1\n'
                '  %r = extractvalue { i8, i1 } %v, 1\n'
                '  ret i1 %r')
        decl = 'define i1 @f(i1 %"a,b")'
        space = parse(body.replace("SEP", " "), decl=decl)
        tab = parse(body.replace("SEP", "\t"), decl=decl)
        self.assertEqual(tab["blocks"], space["blocks"])
        self.assertEqual(emit(tab), emit(space))
        inserted = tab["blocks"][0][1][1]["insert"]
        self.assertEqual(inserted, '%"a,b"')
        self.assertIn(r'Val.reg "\"a,b\""', emit(tab))
        self.assertNotIn("<unsupported>", emit(tab))

    def test_unread_tail_after_quoted_insert_value(self):
        for sep, tail in ((" ", "%x"), ("\t", "junk")):
            with self.subTest(sep=sep):
                line = f'%v = insertvalue {{ i64, i1 }} %p, i1{sep}%"a,b" {tail}, 1'
                self.assertEqual(self.statement(line)["op"], "extram")


class CommaLedContinuation(unittest.TestCase):
    """A line that starts with a comma belongs to the instruction before it."""

    def assert_same_as_one_line(self, split, whole):
        left, right = parse(split), parse(whole)
        self.assertEqual(left["blocks"], right["blocks"])
        self.assertEqual(emit(left), emit(right))

    def test_split_alloca_count_is_one_counted_allocation(self):
        for count in (2, 3):
            whole = f"  %a = alloca i8, i64 {count}, align 8\n  ret i32 %x"
            for split in (f"  %a = alloca i8\n  , i64 {count}, align 8\n  ret i32 %x",
                          f"  %a = alloca i8 ; note\n\n  ; note\n  , i64 {count}\n"
                          "  , align 8\n  ret i32 %x"):
                with self.subTest(split=split):
                    self.assert_same_as_one_line(split, whole)
        two = "  %a = alloca i8\n  , i64 2\n  ret i32 %x"
        self.assertNotEqual(emit(parse(two)), emit(parse(two.replace("i64 2", "i64 3"))))

    def test_split_operand_of_other_instructions(self):
        for head, tail in (("store i32 %x", ", ptr %p"), ("%v = add i32 %x", ", %y"),
                           ("%v = load i32", ", ptr %p")):
            with self.subTest(head=head):
                self.assert_same_as_one_line(f"  {head}\n  {tail}\n  ret i32 %x",
                                             f"  {head}{tail}\n  ret i32 %x")


if __name__ == "__main__":
    unittest.main()
