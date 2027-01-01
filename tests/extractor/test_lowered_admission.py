"""Pointer casts and checked arithmetic in write exclusion and step bounds."""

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


HEADER = 'target datalayout = "e-p:64:64-i64:64"\n'


def parse(body, header=HEADER, params="ptr %p, i32 %x"):
    fn, = K.parse_ll(f"{header}define i64 @run({params}) {{\nentry:\n{body}}}\n")
    return fn


CASTS = """  %a = ptrtoint ptr %p to i64
  %q = inttoptr i64 %a to ptr
  %b = ptrtoint ptr %q to i32
  %r = zext i32 %b to i64
  ret i64 %r
"""
CHECKED = """  %s = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %x, i32 1)
  %v = extractvalue { i32, i1 } %s, 0
  %r = zext i32 %v to i64
  ret i64 %r
"""


class LoweredAdmission(unittest.TestCase):
    def test_certificates_check(self):
        batch = []
        ordered = """  %v = load i32, ptr %p, align 4
  call void @out()
  store i32 %v, ptr %p, align 4
  ret i64 0
"""
        for body in (CASTS, CHECKED, "  call void @out()\n" + CASTS, ordered):
            fn = parse(body)
            plans = {k: v for k, v in ssa.plans(fn).items()
                     if k in ("read_only", "step_bounds")}
            plans.update(ssa.returning_plans(fn))
            out = StringIO()
            K.emit_lean_fn(out, fn)
            definition = out.getvalue().partition("\ndef asmSites_")[0]
            self.assertNotIn("Instr.extram ", definition)
            batch.append((dict(name=fn["name"]), definition, plans))
        self.assertEqual([sorted(plans) for _, _, plans in batch],
                         [["read_only", "step_bounds"], ["read_only", "step_bounds"],
                          ["returning_read_only", "returning_step_bounds"],
                          ["returning_access_order", "returning_defined_stores",
                           "returning_step_bounds"]])
        with tempfile.NamedTemporaryFile() as guard:
            ssa.check(batch, guard)

    def test_defined_stores_with_returning_calls(self):
        kept = parse("""  call void @out()
  store i32 %x, ptr %p, align 4
  ret i64 0
""")
        plans = ssa.returning_plans(kept)
        self.assertEqual(plans["returning_defined_stores"]["registers"], ["x"])
        out = StringIO()
        K.emit_lean_fn(out, kept)
        definition = out.getvalue().partition("\ndef asmSites_")[0]
        with tempfile.NamedTemporaryFile() as guard:
            ssa.check([(dict(name=kept["name"]), definition, plans)], guard)
        # The callee chooses its result, so a stored result gets no proposal.
        forwarded = parse("""  %v = call i32 @status()
  store i32 %v, ptr %p, align 4
  ret i64 0
""")
        self.assertNotIn("returning_defined_stores", ssa.returning_plans(forwarded))

    def test_unmodelled_forms_stay_out(self):
        # A field of a pair returned by an ordinary call has no evaluator.
        opaque = parse("""  %s = call { i32, i1 } @out()
  %v = extractvalue { i32, i1 } %s, 0
  ret i64 0
""")
        self.assertIsNone(ssa.returning_step_plan(opaque))
        narrow = parse(CASTS, header='target datalayout = "e-p:32:32"\n')
        self.assertIsNone(ssa.step_plan(narrow))
        self.assertFalse(ssa.read_only_candidate(narrow))


if __name__ == "__main__":
    unittest.main()
