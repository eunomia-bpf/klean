"""Straight-line assembly templates reach the step-bound check with a binding residual."""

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
                     'target triple = "x86_64-unknown-linux-gnu"\n'
                     "define i64 @run(i64 %a) {\nentry:\n"
                     f"{body}  ret i64 %a\n}}\n")
    return fn


def template(text):
    return parse(f'  call void asm sideeffect "{text}", "r"(i64 %a)\n')


class StepTemplates(unittest.TestCase):
    def check(self, fn, key):
        plans = {key: ssa.returning_plans(fn)[key]}
        out = StringIO()
        K.emit_lean_fn(out, fn)
        definition = out.getvalue().partition("\ndef asmSites_")[0]
        with tempfile.NamedTemporaryFile() as guard:
            ssa.check([(dict(name=fn["name"]), definition, plans)], guard)
        return plans[key]

    def test_straight_template_is_conditional(self):
        for text in ("incq %gs:$0", "lock xaddq $0, %gs:0", "cli\\0A\\09sti"):
            plan = self.check(template(text), ssa.STEP_TEMPLATES)
            self.assertEqual(plan["residual"], ["binaryBinding"])

    def test_transfers_are_not_proposed(self):
        for text in ("call foo", "rep; stosb", "1: jmp 1b", "ud2", "pause # c\\0ajmp f",
                     "pause /* # */ ; jmp f", "addl $$1, %gs:0\\0A\\09lock"):
            self.assertNotIn(ssa.STEP_TEMPLATES, ssa.returning_plans(template(text)))

    def test_blank_template_stays_unconditional(self):
        fn = template("")
        self.assertNotIn(ssa.STEP_TEMPLATES, ssa.returning_plans(fn))
        self.assertNotIn("residual", self.check(fn, "returning_step_bounds"))


if __name__ == "__main__":
    unittest.main()
