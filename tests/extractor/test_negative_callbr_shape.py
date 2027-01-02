"""Negative soundness tests for tampered `callbr` shapes: a `callbr`
whose `to label` head, indirect label list, or trailing bundle is
missing, malformed, or result-named must stay an `extram` statement
and must not become a `Term.callbr` terminator. Each refusal is
paired with the well-formed `callbr` spelling, which is itself
refused at emission (the template destination is unmodelled) but
keeps its terminator, so the refusals below come from the parse
shape, not from the `callbr` family."""

from io import StringIO
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def first_op(fn):
    return fn["blocks"][0][1][0]["op"]


WELL_FORMED = ('  callbr void asm sideeffect "jmp ${0:l}", "!i"() '
               'to label %fallthrough [label %l1, label %l2]\n'
               'fallthrough:\n  ret i32 %x\n'
               'l1:\n  ret i32 1\n'
               'l2:\n  ret i32 2')


class NegativeCallbrShape(unittest.TestCase):
    def test_well_formed_callbr_keeps_terminator(self):
        # The untampered pair: a complete `callbr` parses as a
        # terminator and emits `Term.callbr` with both the fallthrough
        # and every indirect label.
        fn = parse(WELL_FORMED)
        self.assertEqual(first_op(fn), "callbr")
        out = emit(fn)
        self.assertIn("Term.callbr", out)
        self.assertIn('"fallthrough"', out)
        self.assertIn('"l1"', out)
        self.assertIn('"l2"', out)

    def assert_refused(self, body):
        # A tampered `callbr` degrades to `extram` and the block
        # falls back to `Term.unreachable`: no destination survives.
        with self.subTest(body=body):
            fn = parse(body)
            self.assertEqual(first_op(fn), "extram")
            out = emit(fn)
            self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
            self.assertIn("Term.unreachable", out)
            self.assertNotIn("Term.callbr", out)
            self.assertNotIn("Term.br", out)
            self.assertNotIn("Term.cbr", out)

    def test_missing_indirect_list_is_refused(self):
        self.assert_refused('  callbr void asm sideeffect "jmp ${0:l}", "!i"() '
                            'to label %fallthrough\n'
                            'fallthrough:\n  ret i32 %x')

    def test_missing_to_label_is_refused(self):
        self.assert_refused('  callbr void asm sideeffect "jmp ${0:l}", "!i"() '
                            '[label %l1, label %l2]\n'
                            'l1:\n  ret i32 1')

    def test_unnamed_indirect_label_is_refused(self):
        # An indirect entry without `label` must not be absorbed as a
        # destination.
        self.assert_refused('  callbr void asm sideeffect "jmp ${0:l}", "!i"() '
                            'to label %fallthrough [label %l1, %l2]\n'
                            'fallthrough:\n  ret i32 %x\n'
                            'l1:\n  ret i32 1\n'
                            'l2:\n  ret i32 2')

    def test_junk_after_indirect_list_is_refused(self):
        self.assert_refused('  callbr void asm sideeffect "jmp ${0:l}", "!i"() '
                            'to label %fallthrough [label %l1, label %l2] junk\n'
                            'fallthrough:\n  ret i32 %x\n'
                            'l1:\n  ret i32 1\n'
                            'l2:\n  ret i32 2')

    def test_trailing_comma_in_indirect_list_is_refused(self):
        # A trailing comma leaves an empty indirect entry, which is
        # not a destination.
        self.assert_refused('  callbr void asm sideeffect "jmp ${0:l}", "!i"() '
                            'to label %fallthrough [label %l1,]\n'
                            'fallthrough:\n  ret i32 %x\n'
                            'l1:\n  ret i32 1')

    def test_unnamed_fallthrough_is_refused(self):
        # The fallthrough must be written `label %name`; a bare name
        # must not become the default destination.
        self.assert_refused('  callbr void asm sideeffect "jmp ${0:l}", "!i"() '
                            'to label fallthrough [label %l1]\n'
                            'fallthrough:\n  ret i32 %x\n'
                            'l1:\n  ret i32 1')


if __name__ == "__main__":
    unittest.main()
