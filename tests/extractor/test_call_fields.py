"""Field reads of two-word call results in the returning-call replay."""

from pathlib import Path
from io import StringIO
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def parse(body):
    fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                     "define i64 @run(ptr %p, i1 %c) {\nentry:\n"
                     f"{body}}}\n")
    return fn


FIELDS = """  %s = call { i64, ptr } @out()
  %a = extractvalue { i64, ptr } %s, 0
  %b = extractvalue { i64, ptr } %s, 1
  ret i64 %a
"""
RETURNING = ["returning_access_order", "returning_read_only", "returning_step_bounds"]


class CallFields(unittest.TestCase):
    def test_certificates_check(self):
        ordered = """  %v = load i64, ptr %p, align 8
  %s = call { i64, i64 } @out()
  %a = extractvalue { i64, i64 } %s, 1
  store i64 %a, ptr %p, align 8
  ret i64 %v
"""
        batch = []
        for body, expected in ((FIELDS, RETURNING[1:]),
                               (ordered, ["returning_access_order", "returning_step_bounds"])):
            fn = parse(body)
            plans = ssa.returning_plans(fn)
            self.assertEqual(sorted(plans), expected)
            out = StringIO()
            K.emit_lean_fn(out, ssa.call_fields(fn))
            definition = out.getvalue().partition("\ndef asmSites_")[0]
            self.assertIn("Instr.extractvalue", definition)
            self.assertNotIn("Instr.extram", definition)
            batch.append((dict(name=fn["name"]), definition, plans))
        with tempfile.NamedTemporaryFile() as guard:
            ssa.check(batch, guard)

    def test_parsed_body_is_unchanged(self):
        fn = parse(FIELDS)
        identity = K.canon_fn(fn)
        ssa.returning_plans(fn)
        self.assertEqual(K.canon_fn(fn), identity)

    def test_other_aggregates_are_unmodelled_members(self):
        # Untracked members emit as arbitrary values, so these bodies plan.
        # Only a direct two-word call result gets the field annotation; a
        # read through a phi or select, or of a wider or three-word result,
        # is left as a plain member read.
        joined = """  %s = call { i64, i64 } @out()
  br i1 %c, label %l, label %r
l:
  br label %r
r:
  %j = phi { i64, i64 } [ %s, %entry ], [ %s, %l ]
  %a = extractvalue { i64, i64 } %j, 0
  ret i64 %a
"""
        wide = FIELDS.replace("{ i64, ptr }", "{ i128, ptr }")
        three = FIELDS.replace("{ i64, ptr }", "{ i64, ptr, i64 }")
        for body in (joined, wide, three):
            fn = parse(body)
            self.assertEqual(sorted(ssa.returning_plans(fn)),
                             ["returning_read_only", "returning_step_bounds"])
            annotated = ssa.call_fields(fn)
            self.assertFalse(any(i.get("call_field")
                                 for _, ins in annotated["blocks"] for i in ins))


if __name__ == "__main__":
    unittest.main()
