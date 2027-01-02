"""Negative soundness tests for malformed `indirectbr` spellings the
other negative suites do not pin: a well-formed `indirectbr` stays an
`extram` statement but keeps its address and destination list in the
parsed statement, while a junk destination, a missing bracket, or an
empty destination list must drop the address and destinations
entirely. Fingerprint retention for well-formed forms is pinned by
`test_indirectbr.py` via `canon_fn`. Accepting a malformed list would
invent a CFG edge the replay cannot follow; dropping a well-formed
list would hash two functions that jump to different blocks alike."""

from io import StringIO
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def parse(body, decl="define i32 @f(ptr %p)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def first_op(fn):
    return fn["blocks"][0][1][0]["op"]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


class NegativeIndirectbrShape(unittest.TestCase):
    def test_well_formed_indirectbr_keeps_address_and_targets(self):
        # The untampered pair: unsupported, but the address and both
        # destinations survive into the parsed form.
        fn = parse("  indirectbr ptr %p, [label %a, label %b]\n"
                   "a:\n  ret i32 1\nb:\n  ret i32 2")
        self.assertEqual(first_op(fn), "extram")
        self.assertEqual(fn["blocks"][0][1][0]["addr"], "%p")
        self.assertEqual(fn["blocks"][0][1][0]["targets"], ["%a", "%b"])
        self.assertIn("Term.unreachable", emit(fn))

    def test_addrspace_indirectbr_keeps_address_and_targets(self):
        fn = parse("  indirectbr ptr addrspace(0) %p, [label %a]\n"
                   "a:\n  ret i32 1")
        self.assertEqual(fn["blocks"][0][1][0]["addr"], "%p")
        self.assertEqual(fn["blocks"][0][1][0]["targets"], ["%a"])

    def test_junk_destination_drops_address_and_targets(self):
        # A destination that is not a `label %name` entry must not
        # leave a partial destination list behind.
        fn = parse("  indirectbr ptr %p, [label %a, junk]\n"
                   "a:\n  ret i32 1")
        self.assertEqual(first_op(fn), "extram")
        self.assertNotIn("addr", fn["blocks"][0][1][0])
        self.assertNotIn("targets", fn["blocks"][0][1][0])

    def test_missing_bracket_drops_address_and_targets(self):
        fn = parse("  indirectbr ptr %p, label %a\n"
                   "a:\n  ret i32 1")
        self.assertEqual(first_op(fn), "extram")
        self.assertNotIn("addr", fn["blocks"][0][1][0])
        self.assertNotIn("targets", fn["blocks"][0][1][0])

    def test_empty_destination_list_drops_address_and_targets(self):
        fn = parse("  indirectbr ptr %p, []")
        self.assertEqual(first_op(fn), "extram")
        self.assertNotIn("addr", fn["blocks"][0][1][0])
        self.assertNotIn("targets", fn["blocks"][0][1][0])

    def test_missing_comma_drops_address_and_targets(self):
        fn = parse("  indirectbr ptr %p [label %a]\n"
                   "a:\n  ret i32 1")
        self.assertEqual(first_op(fn), "extram")
        self.assertNotIn("addr", fn["blocks"][0][1][0])
        self.assertNotIn("targets", fn["blocks"][0][1][0])


if __name__ == "__main__":
    unittest.main()
