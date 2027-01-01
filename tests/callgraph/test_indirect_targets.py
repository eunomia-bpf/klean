"""Regression tests for indirect call-table linkage and cross-unit ambiguity."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver" / "flow"))

import indirect_targets as indirect  # noqa: E402


class IndirectTargetsLinkageTest(unittest.TestCase):
    def test_interposable_linkages_are_skipped(self):
        interposable = [
            "weak",
            "weak_odr",
            "linkonce",
            "linkonce_odr",
            "common",
            "extern_weak",
            "available_externally",
            "appending",
        ]
        for linkage in interposable:
            ir = f"@ops = {linkage} constant [1 x ptr] [ptr @quiet]\n"
            roots, slots, mutable = indirect.initializers(ir, set())
            self.assertEqual(roots, {}, f"{linkage} root must be rejected")
            self.assertEqual(slots, {}, f"{linkage} slot must be rejected")
            self.assertEqual(mutable, set(), f"{linkage} mutable set must be empty")

    def test_strong_and_local_constant_tables_remain_accepted(self):
        ir = (
            "@ops = dso_local local_unnamed_addr constant [1 x ptr] [ptr @quiet]\n"
            "@local_ops = internal constant [1 x ptr] [ptr @quiet]\n"
            "@priv_ops = private constant [1 x ptr] [ptr @quiet]\n"
        )
        roots, slots, mutable = indirect.initializers(ir, set())
        self.assertIn("@ops", roots)
        self.assertIn("@local_ops", roots)
        self.assertIn("@priv_ops", roots)
        self.assertEqual(slots[("@ops", 0)].initial, frozenset(["quiet"]))
        self.assertEqual(slots[("@local_ops", 0)].initial, frozenset(["quiet"]))
        self.assertEqual(slots[("@priv_ops", 0)].initial, frozenset(["quiet"]))
        self.assertEqual(mutable, set())

    def test_ambiguous_non_local_rejected_while_local_preserved(self):
        unit_a = (
            "@ops = constant [1 x ptr] [ptr @quiet]\n"
            "@priv = internal constant [1 x ptr] [ptr @quiet]\n"
        )
        unit_b = (
            "@ops = constant [1 x ptr] [ptr @writer]\n"
            "@priv = constant [1 x ptr] [ptr @writer]\n"
        )
        amb = indirect.ambiguous_globals([unit_a, unit_b])
        self.assertEqual(amb, frozenset(["@ops"]))
        _, slots_a, _ = indirect.initializers(unit_a, set(), ambiguous=amb)
        self.assertNotIn(("@ops", 0), slots_a)
        self.assertEqual(slots_a[("@priv", 0)].initial, frozenset(["quiet"]))

    def _run_scc(self, units, options=("--propose-only",)):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            for name, content in units.items():
                (work / name).write_text(content, encoding="utf-8")
            out_json = work / "report.json"
            proc = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "solver/flow/scc_summary.py"),
                    "--work-dir",
                    str(work),
                    *options,
                    "--json",
                    str(out_json),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=True,
            )
            return json.loads(out_json.read_text(encoding="utf-8")), json.loads(proc.stdout)

    def test_dispatch_replays_independent_ranges_for_each_register(self):
        # Joining the two registers together would allow both a zero divisor
        # and a shift by 32. Either endpoint is legal in the other register.
        ir = """@divisors = internal constant [2 x ptr] [ptr @one, ptr @wide]
@shifts = internal constant [2 x ptr] [ptr @zero, ptr @high]

define internal i32 @one() {
entry:
  ret i32 1
}
define internal i32 @wide() {
entry:
  ret i32 32
}
define internal i32 @zero() {
entry:
  ret i32 0
}
define internal i32 @high() {
entry:
  ret i32 31
}
define internal i32 @choose(i64 %i, i32 %x) {
entry:
  %p = getelementptr [2 x ptr], ptr @divisors, i64 0, i64 %i
  %q = getelementptr [2 x ptr], ptr @shifts, i64 0, i64 %i
  %divisor = load ptr, ptr %p
  %shift = load ptr, ptr %q
  %d = call i32 %divisor()
  %n = call i32 %shift()
  %a = udiv i32 %x, %d
  %b = shl i32 %a, %n
  %c = icmp eq i32 %b, 0
  br i1 %c, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 0
}
"""
        report, stats = self._run_scc({
            "valid.ll": ir,
            "zero.ll": ir.replace("ptr @one,", "ptr @zero,"),
            "wide.ll": ir.replace("ptr @high]", "ptr @wide]"),
            "poison.ll": ir.replace("ret i32 31", "ret i32 poison"),
            "mutable.ll": ir.replace("@divisors = internal constant", "@divisors = internal global"),
        }, ("--dispatch", "--owned", "divisors"))
        self.assertTrue(stats["replayed"])
        self.assertEqual(stats["symbolic_dispatch"]["additional_callers"], 1)
        callers = {r["unit"]: r for r in report["rows"] if r["name"] == "choose"}
        valid = callers.pop("valid.ll")
        self.assertEqual(valid["symbolic_dispatch"]["return_ranges"], {
            "%divisor": {"lower": 1, "upper": 32},
            "%shift": {"lower": 0, "upper": 31},
        })
        for name, row in callers.items():
            self.assertNotIn("symbolic_dispatch", row, name)

    def test_two_unit_weak_table_overridden_by_strong_writer_stays_open(self):
        unit_caller = """target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@ops = weak constant [1 x ptr] [ptr @quiet]

define void @quiet() {
entry:
  ret void
}

define void @caller() {
entry:
  %slot = getelementptr inbounds [1 x ptr], ptr @ops, i64 0, i64 0
  %fn = load ptr, ptr %slot
  call void %fn()
  ret void
}
"""
        unit_strong = """target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = global i32 0
@ops = constant [1 x ptr] [ptr @writer]

define void @writer() {
entry:
  store i32 1, ptr @g
  ret void
}
"""
        report, stats = self._run_scc({"a_caller.ll": unit_caller, "b_strong.ll": unit_strong})
        self.assertEqual(stats["resolved_indirect"], 0)
        caller = next(r for r in report["rows"] if r["name"] == "caller")
        self.assertIn("write", caller["effects"])
        self.assertEqual(caller["sites"][0]["targets"], [])

    def test_two_unit_duplicate_strong_table_stays_open(self):
        unit_a = """target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@ops = constant [1 x ptr] [ptr @quiet]

define void @quiet() {
entry:
  ret void
}

define void @caller() {
entry:
  %slot = getelementptr inbounds [1 x ptr], ptr @ops, i64 0, i64 0
  %fn = load ptr, ptr %slot
  call void %fn()
  ret void
}
"""
        unit_b = """target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = global i32 0
@ops = constant [1 x ptr] [ptr @writer]

define void @writer() {
entry:
  store i32 1, ptr @g
  ret void
}
"""
        report, stats = self._run_scc({"a_dup.ll": unit_a, "b_dup.ll": unit_b})
        self.assertEqual(stats["resolved_indirect"], 0)
        caller = next(r for r in report["rows"] if r["name"] == "caller")
        self.assertIn("write", caller["effects"])
        self.assertEqual(caller["sites"][0]["targets"], [])

    def test_two_unit_unique_strong_table_still_resolves(self):
        unit_a = """target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@ops = dso_local constant [1 x ptr] [ptr @quiet]

define void @quiet() {
entry:
  ret void
}

define void @caller() {
entry:
  %slot = getelementptr inbounds [1 x ptr], ptr @ops, i64 0, i64 0
  %fn = load ptr, ptr %slot
  call void %fn()
  ret void
}
"""
        report, stats = self._run_scc({"a_unique.ll": unit_a})
        self.assertEqual(stats["resolved_indirect"], 1)
        caller = next(r for r in report["rows"] if r["name"] == "caller")
        self.assertNotIn("write", caller["effects"])
        self.assertEqual(len(caller["sites"][0]["targets"]), 1)


    def test_two_unit_constant_vs_non_pointer_global_rejected(self):
        unit_a = "@ops = constant [1 x ptr] [ptr @quiet]\n"
        unit_b = "@ops = global i64 0\n"
        amb = indirect.ambiguous_globals([unit_a, unit_b])
        self.assertIn("@ops", amb)
        _, slots, _ = indirect.initializers(unit_a, set(), ambiguous=amb)
        self.assertEqual(slots, {})

if __name__ == "__main__":
    unittest.main()
