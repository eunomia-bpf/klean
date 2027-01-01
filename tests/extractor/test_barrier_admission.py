"""Blank assembly templates reach the returning-call replay. Others do not."""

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


def parse(template):
    fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                     "define i64 @run(ptr %p) {\nentry:\n"
                     f'  call void asm sideeffect "{template}", "~{{memory}}"()\n'
                     "  %v = load i64, ptr %p, align 8\n"
                     "  store i64 %v, ptr %p, align 8\n"
                     "  ret i64 %v\n}\n")
    return fn


class BarrierAdmission(unittest.TestCase):
    def test_blank_template_checks(self):
        fn = parse("")
        self.assertNotIn("read_only", ssa.plans(fn))
        plans = ssa.returning_plans(fn)
        self.assertEqual(sorted(plans), ["returning_access_order", "returning_defined_stores"])
        out = StringIO()
        K.emit_lean_fn(out, fn)
        definition = out.getvalue().partition("\ndef asmSites_")[0]
        with tempfile.NamedTemporaryFile() as guard:
            ssa.check([(dict(name=fn["name"]), definition, plans)], guard)

    def test_instructions_are_rejected(self):
        self.assertEqual(ssa.returning_plans(parse("mfence")), {})


if __name__ == "__main__":
    unittest.main()
