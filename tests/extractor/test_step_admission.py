"""No step bound or caller budget covers a function the model cannot follow."""

from collections import Counter
from hashlib import sha1
import json
from pathlib import Path
import sys
import tempfile
import unittest
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import extract as K
import forward
import ssa

HEADER = ('target datalayout = "e-p:64:64-i64:64"\n'
          "@g = external global i32\n")
SCALAR = "load volatile i32, ptr %p"
# Each replaces the scalar load with an operand the lowering leaves open.
UNRESOLVED = {
    "unsized": "load volatile float, ptr %p",
    "unsupported": "load volatile i32, ptr getelementptr (i32, ptr @g, i64 1)",
    "vector": "add <2 x i32> zeroinitializer, zeroinitializer",
}


def straight(entry, before=""):
    return (f"{HEADER}define void @f(ptr %p) {{\nentry:\n{before}"
            f"  %v = {entry}\n  ret void\n}}\n")


def latch(entry):
    return (f"{HEADER}define void @f(ptr %p) {{\nentry:\n  %v = {entry}\n"
            "  br label %loop\n"
            "loop:\n  %i = phi i8 [ 8, %entry ], [ %next, %loop ]\n"
            "  %next = sub i8 %i, 1\n"
            "  %more = icmp ne i8 %next, 0\n"
            "  br i1 %more, label %loop, label %done\n"
            "done:\n  ret void\n}\n")


def caller(call, declaration="declare void @g2()\n"):
    return (f"{declaration}define void @f(ptr %p) {{\nentry:\n  br label %loop\n"
            "loop:\n  %i = phi i8 [ 8, %entry ], [ %next, %loop ]\n"
            f"  {call}\n"
            "  %next = sub i8 %i, 1\n"
            "  %more = icmp ne i8 %next, 0\n"
            "  br i1 %more, label %loop, label %done\n"
            "done:\n  ret void\n}\n")


# A barrier puts the straight-line function on the returning machine.
BARRIER = '  call void asm sideeffect "mfence", "~{memory}"()\n'


class StepAdmission(unittest.TestCase):
    def forward_plans(self, source, step_only):
        """The proposals the sweep submits, and its inventory counts."""
        with tempfile.TemporaryDirectory() as work:
            Path(work, "unit.ll").write_text(source)
            counts = Counter()
            rows = list(forward.candidates(Path(work), None, counts, step_only=step_only))
        return {key for _, row in rows for key in row["plans"]}, counts

    def ssa_rows(self, source):
        with tempfile.TemporaryDirectory() as work:
            Path(work, "ir").mkdir()
            Path(work, "ir/unit.ll").write_text(source)
            pack = Path(work, "pack.toml")
            pack.write_text("")
            inventory = {quote(fn["name"], safe="$") + "@unit.ll":
                         sha1(K.canon_fn(fn).encode()).hexdigest()[:16]
                         for fn in K.iter_functions(source)}
            return list(ssa.candidates(Path(work), None, pack, inventory))

    def ssa_keys(self, source):
        return {key for _, _, proposed in self.ssa_rows(source) for key in proposed}

    def published(self, source):
        with tempfile.TemporaryDirectory() as work:
            Path(work, "unit.ll").write_text(source)
            output = Path(work, "report.json")
            forward.replay(Path(work), None, output, loop_visits=0, step_only=True)
            rows = output.with_suffix(".jsonl").read_text().splitlines()
        return [key for row in rows for key in json.loads(row)["plans"]]

    def test_unresolved_operands_have_no_step_bound(self):
        shapes = {"straight": (straight, "step_bounds"),
                  "returning": (lambda load: straight(load, BARRIER), "returning_step_bounds"),
                  "loop": (latch, ssa.LOOPS)}
        for shape, (source, key) in shapes.items():
            with self.subTest(shape=shape):
                self.assertIn(key, self.ssa_keys(source(SCALAR)))
            for marker, entry in UNRESOLVED.items():
                with self.subTest(shape=shape, marker=marker):
                    # The loop-free sweep rows open an unread address.
                    if marker == "unsupported" and shape != "loop":
                        self.assertIn(key, self.ssa_keys(source(entry)))
                    else:
                        self.assertFalse(set(ssa.STEP_BOUNDS) & self.ssa_keys(source(entry)))
                    for step_only in (False, True):
                        plans, counts = self.forward_plans(source(entry), step_only)
                        self.assertFalse({"StepBound", "CallerBound"} & plans)
                        # The function stays in the inventory.
                        self.assertEqual((counts["total"], counts["cyclic"]),
                                         (1, int(step_only and shape == "loop")))

    def test_external_call_operands_are_not_read(self):
        address = "ptr getelementptr (i32, ptr @g, i64 1)"
        call = straight(SCALAR, f"  call void @h({address})\n") + "declare void @h(ptr)\n"
        self.assertIn("returning_step_bounds", self.ssa_keys(call))
        # An intrinsic may run inside the model, so its operand is opened.
        swap = straight(SCALAR, "  %s = call i64 @llvm.bswap.i64(i64 ptrtoint "
                                "(ptr getelementptr (i32, ptr @g, i64 1) to i64))\n")
        # So is a later access to the address the external call was given.
        later = call.replace(SCALAR, "load volatile i32, " + address)
        for source in (swap, later):
            [(_, definition, _)] = self.ssa_rows(source)
            self.assertIn("\ndef open_", definition)

    def test_unread_operands_become_parameters(self):
        address = "ptr getelementptr (i32, ptr @g, i64 1)"
        for entry in (f"load volatile i32, {address}\n  store i32 1, {address}",
                      "store ptr @g, ptr %p\n  %x = add i64 0, ptrtoint (ptr @g to i64)"):
            with self.subTest(entry=entry):
                rows = self.ssa_rows(straight(entry))
                [(row, definition, proposed)] = rows
                closed, _, opened = definition.partition("\ndef open_")
                self.assertIn('("<open0>", Ty.i 64), ("<open1>", Ty.i 64)', opened)
                self.assertFalse(K.unresolved(opened))
                # Other properties keep the definition that stops there.
                self.assertTrue(K.unresolved(closed))
                ssa.check([(row, definition, {k: v for k, v in proposed.items()
                                              if k in ssa.STEP_BOUNDS})])

    def test_unopened_operands_have_no_step_bound(self):
        # An ordered store is not modelled, whatever its operands are.
        for entry in ("store atomic i32 1, ptr %p seq_cst, align 4",
                      "store atomic i32 1, ptr %p release, align 4"):
            with self.subTest(entry=entry):
                self.assertFalse(set(ssa.STEP_BOUNDS) & self.ssa_keys(straight(entry)))
                for step_only in (False, True):
                    plans, _ = self.forward_plans(straight(entry), step_only)
                    self.assertFalse({"StepBound", "CallerBound"} & plans)

    def test_publication(self):
        self.assertEqual(self.published(latch(SCALAR)), ["StepBound"])
        self.assertEqual(self.published(latch(UNRESOLVED["unsized"])), [])
        rows = self.ssa_rows(latch(SCALAR))
        ssa.check([(row, definition, {ssa.LOOPS: proposed[ssa.LOOPS]})
                   for row, definition, proposed in rows])

    def test_returns_twice_has_no_caller_budget(self):
        named = caller("call void @g2()")
        indirect = caller("call void %p()", "")
        for source in (named, indirect):
            plans, _ = self.forward_plans(source, True)
            self.assertIn("CallerBound", plans)
            self.assertEqual(self.published(source), ["CallerBound"])
        self.assertIn("CallerBound", self.forward_plans(named, False)[0])
        for source in (named.replace("declare void @g2()", "declare void @g2() returns_twice"),
                       indirect.replace("call void %p()", "call void %p() returns_twice")):
            for step_only in (False, True):
                plans, counts = self.forward_plans(source, step_only)
                self.assertNotIn("CallerBound", plans)
                self.assertEqual(counts["total"], 1)
            self.assertEqual(self.published(source), [])


if __name__ == "__main__":
    unittest.main()
