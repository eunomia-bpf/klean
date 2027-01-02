"""Arbitrary assembly templates reach only the step bound and explicit store replays."""

from hashlib import sha1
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
        self.assertEqual(sorted(plans), ["returning_access_order", "returning_step_bounds"])
        steps = plans["returning_step_bounds"]
        self.assertTrue(steps["assembly"])
        self.assertFalse(steps["nonblank_assembly"])
        out = StringIO()
        K.emit_lean_fn(out, fn)
        definition = out.getvalue().partition("\ndef asmSites_")[0]
        ssa.check([(dict(name=fn["name"]), definition, plans)])

    def test_instructions_are_rejected(self):
        plans = ssa.returning_plans(parse("mfence"))
        self.assertEqual(sorted(plans), ["returning_step_bounds", ssa.STEP_TEMPLATES])
        self.assertTrue(plans["returning_step_bounds"]["nonblank_assembly"])

    def test_escaped_whitespace_is_reported_blank(self):
        blank, mixed = parse(r"\0A\09"), parse(r"\0A\09mfence")
        for fn, nonblank in ((blank, False), (mixed, True)):
            classes = ssa.assembly_classes(fn)
            self.assertTrue(classes["assembly"])
            self.assertEqual(classes["nonblank_assembly"], nonblank)
        # Proof admission still reads the printed template.
        self.assertFalse(any(ssa.barrier(i) for _, ins in blank["blocks"] for i in ins))

    def test_only_explicit_stores_cross_nonblank_assembly(self):
        source = """define void @write(ptr %p, i32 %x) {
entry:
  call void asm sideeffect "mfence", "~{memory}"()
  store i32 %x, ptr %p
  ret void
}
"""
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            (work / "ir").mkdir()
            pack = ROOT / "tests/extractor/preempt.toml"

            def candidates(text):
                (work / "ir/input.ll").write_text(text)
                fn, = K.parse_ll(text)
                inventory = {"write@input.ll": sha1(K.canon_fn(fn).encode()).hexdigest()[:16]}
                return list(ssa.candidates(work, None, pack, inventory))

            batch = candidates(source)
            (_, definition, plans), = batch
            self.assertIn('Callee.asm "mfence"', definition)
            self.assertEqual(sorted(plans), ["reduced_stores", "returning_step_bounds", ssa.STEP_TEMPLATES])
            self.assertTrue(plans["returning_step_bounds"]["assembly"])
            with tempfile.NamedTemporaryFile() as guard:
                ssa.check(batch, guard)
            self.assertEqual(candidates(source.replace(") {", ") returns_twice {")), [])
            self.assertEqual(candidates(source.replace("  store", "  %v = fneg float 1.0\n  store")), [])

    def test_step_bound_keeps_assembly_transfers_and_loops_out(self):
        loop, = K.parse_ll("""define void @spin(i1 %c) {
entry:
  br label %again
again:
  call void asm sideeffect "pause", ""()
  br i1 %c, label %again, label %out
out:
  ret void
}
""")
        self.assertIsNone(ssa.returning_step_plan(loop))
        goto, = K.parse_ll("""define void @jump() {
entry:
  callbr void asm sideeffect "jmp ${0:l}", "!i"() to label %a [label %b]
a:
  ret void
b:
  ret void
}
""")
        self.assertIsNone(ssa.returning_step_plan(goto))


if __name__ == "__main__":
    unittest.main()
