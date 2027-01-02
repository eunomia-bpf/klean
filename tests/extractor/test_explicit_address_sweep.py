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


def rows(body, explicit=True, layout="e-p:64:64-i64:64"):
    source = (f'target datalayout = "{layout}"\n'
              f"define i64 @read(ptr %p) {{\nentry:\n{body}}}\n")
    fn, = K.iter_functions(source)
    product = ssa.rp.ReducedProduct(fn)
    if explicit:
        product.explicit = lambda: next(K.iter_functions(source, expand_addresses=True,
                                                          constants_only=True))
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

    def test_padded_i8_stride_keeps_the_address_unread(self):
        body = f"  %v = load i8, {GLOBAL}, align 1\n  ret i64 0\n"
        (row, definition, _), = rows(body)
        self.assertIn("Instr.gep (Ty.i 8)", definition)
        self.assertEqual([], rows(body, layout="e-p:64:64-i8:32"))

    def test_compact_proofs_are_not_replaced(self):
        body = "  %v = load i64, ptr %p, align 8\n  ret i64 %v\n"
        self.assertEqual(rows(body, explicit=False), rows(body))

    def test_still_extra_body_adds_nothing(self):
        # An address in another space has no explicit lowering.
        body = ("  %v = load i64, ptr addrspace(256) getelementptr "
                "(i8, ptr addrspace(256) @g, i64 8), align 8\n  ret i64 %v\n")
        self.assertEqual([], rows(body))

    def test_retry_rewrites_only_constant_expressions(self):
        # A tagged stack pointer has no integer value, and a shared vector
        # copy is one access. Neither may change on the explicit body.
        stack = ("  %a = alloca [2 x i64], align 8\n"
                 "  %q = getelementptr inbounds i64, ptr %a, i64 1\n"
                 "  store i64 1, ptr %q, align 8\n")
        vector = ("  %w = load <2 x i64>, ptr %p, align 16\n"
                  "  store <2 x i64> %w, ptr %p, align 16\n")
        tail = f"  %v = load i64, {GLOBAL}, align 8\n  ret i64 %v\n"
        for prefix, absent in ((stack, "Instr.ptrtoint"), (vector, "copy.")):
            for _, definition, _ in rows(prefix + tail):
                self.assertNotIn(absent, definition)
        (row, definition, plans), = rows(stack + tail)
        self.assertTrue(row["explicit_addresses"])
        self.assertIn("step_bounds", plans)
        self.assertEqual([], rows(vector + tail))


if __name__ == "__main__":
    unittest.main()
