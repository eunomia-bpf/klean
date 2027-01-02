"""The whole-build SSA replay reads constant addresses the compact body leaves open."""

from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K

GLOBAL = "ptr getelementptr inbounds (i8, ptr @g, i64 8)"


def rows(body, explicit=True):
    source = ('target datalayout = "e-p:64:64-i64:64"\n'
              f"define i64 @read(ptr %p) {{\nentry:\n{body}}}\n")
    fn, = K.iter_functions(source)
    product = ssa.rp.ReducedProduct(fn)
    if explicit:
        product.explicit = lambda: next(K.iter_functions(source, expand_addresses=True))
    inputs = [("unit", "read@unit", "identity", False, product)]
    original, ssa.functions = ssa.functions, lambda *_: iter(inputs)
    try:
        return list(ssa.candidates(None, None, None, None))
    finally:
        ssa.functions = original


class ExplicitAddressSweep(unittest.TestCase):
    def test_constant_load_is_proved_on_the_explicit_body(self):
        body = f"  %v = load i64, {GLOBAL}, align 8\n  ret i64 %v\n"
        self.assertEqual([], rows(body, explicit=False))
        checked = rows(body)
        (row, definition, plans), = checked
        self.assertTrue(row["explicit_addresses"])
        self.assertEqual("identity", row["ir_hash"])
        self.assertNotIn("Instr.extram", definition)
        self.assertIn("read_only", plans)
        self.assertIn("step_bounds", plans)
        ssa.check(checked)

    def test_open_operand_gains_only_step_bounds(self):
        body = ("  %v = load i64, ptr %p, align 8\n"
                "  %s = add i64 %v, ptrtoint (ptr @g to i64)\n  ret i64 %s\n")
        compact = rows(body, explicit=False)
        (_, _, before), = compact
        checked = rows(body)
        self.assertEqual(compact[0], checked[0])
        _, (row, _, after) = checked
        self.assertTrue(row["explicit_addresses"])
        self.assertEqual({"step_bounds"}, set(after))
        self.assertNotIn("step_bounds", before)
        ssa.check(checked)

    def test_still_open_body_adds_nothing(self):
        # Floating-point operands stay unread in either body.
        body = "  store double 1.0, ptr %p, align 8\n  ret i64 0\n"
        self.assertEqual(rows(body, explicit=False), rows(body))


if __name__ == "__main__":
    unittest.main()
