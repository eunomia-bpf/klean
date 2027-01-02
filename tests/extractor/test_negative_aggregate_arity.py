"""Negative soundness tests for aggregate member-operation arity: a
tampered operand count, a non-numeric index, or a surplus operand
must drop the instruction to `Instr.extram` rather than keep a stale
first index and drop the extra operand, while an in-arity untracked
aggregate keeps its member form with the inserted value still
recorded as a use.

Each rejection is paired with the untampered emission it was derived
from, so a drop to `Instr.extram` is attributable to the tamper, not
to a wholesale refusal of the instruction family.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeAggregateArity(unittest.TestCase):
    def test_untracked_aggregate_in_arity_keeps_member_form(self):
        # The untampered neighbours: a non-pair aggregate stays in the
        # untracked member form, with a register insert value kept as a
        # use and a constant insert value recorded as `Val.undef`.
        self.assertIn('Instr.extractvalue (Val.reg "p") 0',
                      emit("%r = extractvalue { i64, i8 } %p, 0"))
        self.assertIn('Instr.insertvalue (Val.reg "p") (Val.reg "v") 0',
                      emit("%r = insertvalue { i64, i8 } %p, i8 %v, 0"))
        self.assertIn('Instr.insertvalue (Val.reg "p") Val.undef 0',
                      emit("%r = insertvalue { i64, i8 } %p, i8 42, 0"))
        # A global source is a real use and stays a glob, not `undef`.
        self.assertIn('Instr.extractvalue (Val.glob "g") 0',
                      emit("%r = extractvalue { i64, i8 } @g, 0"))
        # A leading-zero index in the untracked form is its value.
        self.assertIn('Instr.extractvalue (Val.reg "p") 1',
                      emit("%r = extractvalue { i64, i8 } %p, 01"))

    def test_missing_index_is_extram(self):
        # An in-family instruction with no index at all has nothing to
        # read or write; it must not degrade to a member form.
        for line in ("%r = extractvalue { i64, i8 } %p",
                     "%r = insertvalue { i64, i8 } %p, i8 42"):
            with self.subTest(line=line):
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef',
                              emit(line))
                self.assertNotIn("Instr.extractvalue", emit(line))
                self.assertNotIn("Instr.insertvalue", emit(line))

    def test_non_numeric_index_is_extram(self):
        # A negative, spelled-out or empty index is not a field path;
        # the member form must not be built around a guessed index.
        for line in ("%r = extractvalue { i64, i8 } %p, -1",
                     "%r = extractvalue { i64, i8 } %p, x",
                     "%r = insertvalue { i64, i8 } %p, i8 42, x",
                     "%r = extractvalue [2 x i32] %p, -1"):
            with self.subTest(line=line):
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef',
                              emit(line))
                self.assertNotIn("Instr.extractvalue", emit(line))
                self.assertNotIn("Instr.insertvalue", emit(line))

    def test_surplus_operand_is_extram_not_stale_index(self):
        # A surplus operand does not fit the member grammar: the
        # instruction is refused outright, not degraded to the member
        # form keeping the first index and dropping the surplus.
        for line in ("%r = extractvalue { i64, i8 } %p, 0, 1",
                     "%r = insertvalue { i64, i8 } %p, i8 42, 0, 1",
                     "%r = insertvalue { i64, i8 } %p, i8 42, 0, !dbg"):
            with self.subTest(line=line):
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef',
                              emit(line))
                self.assertNotIn("Instr.extractvalue", emit(line))
                self.assertNotIn("Instr.insertvalue", emit(line))

    def test_trailing_attachment_is_extram(self):
        # An attachment after the index changes the operand shape; the
        # member form must not be built by ignoring it.
        for line in ("%r = extractvalue { i64, i8 } %p, 0 !dbg 1",
                     "%r = insertvalue { i64, i8 } %p, i8 42, 0 !dbg 1"):
            with self.subTest(line=line):
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef',
                              emit(line))
                self.assertNotIn("Instr.extractvalue", emit(line))
                self.assertNotIn("Instr.insertvalue", emit(line))

    def test_empty_source_is_extram(self):
        # No operand at all cannot name a member of anything.
        self.assertIn('Instr.extram "other" 0 Val.undef Val.undef',
                      emit("%r = extractvalue { i64, i8 } , 0"))
        self.assertNotIn("Instr.extractvalue",
                         emit("%r = extractvalue { i64, i8 } , 0"))


if __name__ == "__main__":
    unittest.main()
