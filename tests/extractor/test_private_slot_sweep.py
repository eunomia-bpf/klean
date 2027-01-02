"""The whole-build SSA replay checks functions that write only their own stack slots."""

from io import StringIO
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def parse(body):
    fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                     "define i32 @spill(ptr %p) {\nentry:\n"
                     "  %x = alloca i32, align 4\n"
                     "  call void @llvm.lifetime.start.p0(ptr nonnull %x) #2\n"
                     "  %v = load i32, ptr %p, align 4\n"
                     "  store volatile i32 %v, ptr %x, align 4\n"
                     f"{body}"
                     "  %w = load volatile i32, ptr %x, align 4\n"
                     "  call void @llvm.lifetime.end.p0(ptr nonnull %x) #2\n"
                     "  ret i32 %w\n}\n")
    return fn


def proposals(fn):
    return ssa.private_plans(fn, ssa.plans(fn) | ssa.returning_plans(fn), False)


def replayed(fn, plans):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    ssa.check([(dict(name=fn["name"]), out.getvalue().partition("\ndef asmSites_")[0], plans)])


class PrivateSlotSweep(unittest.TestCase):
    def test_slot_stores_and_markers_are_checked(self):
        fn = parse("")
        self.assertNotIn("read_only", ssa.plans(fn))
        plans = proposals(fn)
        self.assertEqual({"private_read_only"}, set(plans))
        replayed(fn, plans)

    def test_external_calls_use_the_returning_machine(self):
        fn = parse("  call void @external(ptr %p)\n")
        plans = proposals(fn)
        self.assertEqual({"private_returning_read_only"}, set(plans))
        replayed(fn, plans)

    def test_read_order_ignores_slot_accesses(self):
        # The slot is reloaded after the shared store.
        fn = parse("  store i32 %v, ptr %p, align 4\n")
        self.assertNotIn("access_order", ssa.plans(fn))
        plans = proposals(fn)
        self.assertEqual({"private_access_order"}, set(plans))
        replayed(fn, plans)

    def test_escaping_slot_is_neither_proposed_nor_accepted(self):
        fn = parse("  call void @external(ptr %x)\n")
        self.assertEqual({}, proposals(fn))
        with self.assertRaises(subprocess.CalledProcessError):
            replayed(fn, {"private_returning_read_only": {}})

    def test_marker_near_match_is_a_use_of_the_slot(self):
        fn = parse("  call void @llvm.lifetime.startup(ptr %x)\n")
        self.assertEqual({}, proposals(fn))

    def test_slot_store_the_emitter_drops_is_not_erased(self):
        # The emitter writes this store with undefined operands, which Lean keeps.
        fn = parse("  store i32 ptrtoint (ptr @g to i32), ptr %x, align 4\n")
        out = StringIO()
        K.emit_lean_fn(out, fn)
        self.assertIn("Val.undef Val.undef", out.getvalue())
        self.assertEqual({}, proposals(fn))

    def test_shared_store_is_rejected(self):
        fn = parse("  store i32 %v, ptr %p, align 4\n")
        self.assertNotIn("private_read_only", proposals(fn))
        with self.assertRaises(subprocess.CalledProcessError):
            replayed(fn, {"private_read_only": {}})


if __name__ == "__main__":
    unittest.main()
