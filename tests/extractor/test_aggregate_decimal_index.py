"""Zero-padded and long decimal aggregate indices and tracked literals.

LLVM decimal indices are unsigned 32-bit values with any number of leading
zeros; the extractor must classify them by value (so padded pair indices
take the tracked path like the plain spelling), refuse values outside the
index domain as `Instr.extram` without raising, and read long padded
literals without Python's int-string digit limit.
"""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K

ZEROS = "0" * 4400
PAIR_MODULE = """target datalayout = "e-p:64:64-i64:64"
define i8 @f(i8 %x, i8 %y) {{
entry:
  %p = call {{ i8, i1 }} @llvm.uadd.with.overflow.i8(i8 %x, i8 %y)
  %u = insertvalue {{ i8, i1 }} %p, {value}, {index}
  %v = extractvalue {{ i8, i1 }} %u, {field}
  ret i8 %v
}}
"""


def module(index, field, value="i8 7"):
    return PAIR_MODULE.format(index=index, field=field, value=value)


def emit_module(text):
    fn, = K.parse_ll(text)
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return fn, out.getvalue()


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class PairPadding(unittest.TestCase):
    def test_padded_pair_insert_and_extract_are_tracked(self):
        control_fn, control = emit_module(module("0", "0"))
        self.assertIn("Instr.checked .add false 8", control)
        self.assertIn('Instr.insertvalue (Val.reg "p") (Val.int 64 (7)) 0',
                      control)
        self.assertIn('Instr.extractvalue (Val.reg "u") 0', control)
        for index, field in (("00", "0"), ("0000", "0"),
                             ("0000000000000000000000000000000000000000", "00")):
            with self.subTest(index=index, field=field):
                fn, out = emit_module(module(index, field))
                self.assertEqual(out, control)
                self.assertEqual(K.canon_fn(fn), K.canon_fn(control_fn))
        flag_fn, flag = emit_module(module("01", "1", "i1 1"))
        self.assertIn('Instr.insertvalue (Val.reg "p") (Val.int 64 (1)) 1',
                      flag)
        self.assertIn('Instr.extractvalue (Val.reg "u") 1', flag)
        self.assertEqual(K.canon_fn(flag_fn),
                         K.canon_fn(K.parse_ll(module("1", "1", "i1 1"))[0]))
        long_flag_fn, long_flag = emit_module(
            module(ZEROS + "01", ZEROS + "1", "i1 1"))
        self.assertEqual(K.canon_fn(long_flag_fn), K.canon_fn(flag_fn))
        self.assertEqual(long_flag, flag)

    def test_wrong_width_value_under_padded_index_is_refused(self):
        for index in ("1", "01", "0001"):
            with self.subTest(index=index):
                out = emit(f"%r = insertvalue {{ i8, i1 }} %p, i8 %v, {index}")
                self.assertIn('Instr.extram "other"', out)
                self.assertNotIn("Instr.insertvalue", out)

    def test_padded_literal_in_tracked_insert(self):
        for literal in ("42", ZEROS + "42"):
            with self.subTest(length=len(literal)):
                out = emit(f"%r = insertvalue {{ i8, i1 }} %p, i8 {literal}, 0")
                self.assertIn('Instr.insertvalue (Val.reg "p") (Val.int 64 (42)) 0',
                              out)


class GenericIndexPadding(unittest.TestCase):
    def test_padded_untracked_index_matches_plain(self):
        for op, plain, padded in (
                ("extractvalue", 0, 0),
                ("extractvalue", 1, 1),
                ("insertvalue", 0, 0),
                ("insertvalue", 1, 1)):
            if op == "extractvalue":
                a = "%r = extractvalue {{ i64, i8 }} %p, {}"
            else:
                a = "%r = insertvalue {{ i64, i8 }} %p, i8 42, {}"
            with self.subTest(op=op, index=padded):
                control = emit(a.format(plain))
                self.assertEqual(emit(a.format(padded)), control)
                self.assertEqual(emit(a.format("0" * 4400 + str(padded))),
                                 control)
                self.assertEqual(emit(a.format("01" if padded == 1 else "00")),
                                 control)

    def test_untracked_insert_literal_has_no_digit_limit(self):
        out = emit(f"%r = insertvalue {{ i64, i8 }} %p, i8 {ZEROS}42, 0")
        self.assertIn('Instr.insertvalue (Val.reg "p") Val.undef 0', out)
        out = emit(f"%r = insertvalue {{ i64, i1 }} %p, i1 {ZEROS}1, 1")
        self.assertIn('Instr.insertvalue (Val.reg "p") (Val.int 64 (1)) 1', out)

    def test_overflowing_index_is_extram(self):
        for token in ("4294967296", ZEROS + "4294967296", "-1"):
            with self.subTest(token=token[:20]):
                line = f"%r = extractvalue {{ i64, i8 }} %p, {token}"
                out = emit(line)
                self.assertIn('Instr.extram "other"', out)
                self.assertNotIn("Instr.extractvalue", out)

    def test_maximum_index_stays_a_member_operation(self):
        for token in ("4294967295", ZEROS + "4294967295"):
            with self.subTest(token=token[:20]):
                out = emit(f"%r = extractvalue {{ i64, i8 }} %p, {token}")
                self.assertIn('Instr.extractvalue (Val.reg "p") 4294967295', out)

    def test_long_zero_padded_one_index_is_one(self):
        out = emit(f"%r = extractvalue {{ i64, i8 }} %p, {ZEROS}1")
        self.assertIn('Instr.extractvalue (Val.reg "p") 1', out)

    def test_neighbour_of_overflowing_index_still_emits(self):
        text = ("define i8 @f({ i64, i8 } %p) {\nentry:\n"
                "  %a = extractvalue { i64, i8 } %p, 4294967296\n"
                "  %b = extractvalue { i64, i8 } %p, 0\n"
                "  %c = insertvalue { i64, i8 } %p, i8 42, 01\n"
                "  ret i8 %b\n}\n")
        fn, = K.parse_ll(text)
        out = StringIO()
        K.emit_lean_fn(out, fn)
        emitted = out.getvalue()
        self.assertIn('{ result := some "a", body := Instr.extram "other"',
                      emitted)
        self.assertIn('{ result := some "b", body := Instr.extractvalue (Val.reg "p") 0 }',
                      emitted)
        self.assertIn('{ result := some "c", body := Instr.insertvalue (Val.reg "p") Val.undef 1 }',
                      emitted)


if __name__ == "__main__":
    unittest.main()
