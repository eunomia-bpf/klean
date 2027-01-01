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

    def _run_scc(self, units, *args):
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
                    "--propose-only", *args,
                    "--json",
                    str(out_json),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=True,
            )
            return json.loads(out_json.read_text(encoding="utf-8")), json.loads(proc.stdout)

    _header = """target datalayout = "e-p:64:64"
target triple = "x86_64-unknown-linux-gnu"
%record = type { %tag, ptr }
%tag = type { i32 }
"""
    _consumer = _header + """
@ops = external local_unnamed_addr constant [2 x %record], align 8

define internal i32 @callback() {
entry:
  ret i32 0
}

define i32 @caller(i64 %i) {
entry:
  %slot = getelementptr [2 x %record], ptr @ops, i64 0, i64 %i, i32 1
  %fn = load ptr, ptr %slot
  %r = call i32 %fn()
  ret i32 %r
}
"""
    _table = ("@ops = dso_local constant [2 x %record] "
              "[%record { %tag zeroinitializer, ptr @callback }, "
              "%record { %tag zeroinitializer, ptr @other }]\n")
    _producer = _header + _table + """
@g = global i32 0

define private i32 @callback() {
entry:
  %p = getelementptr i32, ptr @g, i64 0
  store i32 1, ptr %p
  ret i32 1
}

define internal i32 @other() {
entry:
  ret i32 2
}
"""

    def test_external_table_binds_in_the_defining_unit(self):
        units = {"a.ll": self._consumer, "b.ll": self._producer}
        for flags in [(), ("--memory",), ("--dispatch",)]:
            with self.subTest(flags=flags):
                report, _ = self._run_scc(units, *flags)
                caller = next(r for r in report["rows"] if r["name"] == "caller")
                site, = caller["sites"]
                targets = [report["rows"][j] for j in site["targets"]]
                self.assertEqual([(t["unit"], t["name"]) for t in targets],
                                 [("b.ll", "callback"), ("b.ll", "other")])
                self.assertIn("write", caller["effects"])
                self.assertEqual(site["imported_tables"][0]["table"], "@ops")

    def test_external_table_preserves_distinct_targets_through_select(self):
        consumer = self._consumer.replace("%r = call i32 %fn()", """%c = icmp eq i64 %i, 0
  %selected = select i1 %c, ptr %fn, ptr @callback
  %r = call i32 %selected()""")
        report, _ = self._run_scc({"a.ll": consumer, "b.ll": self._producer})
        caller = next(r for r in report["rows"] if r["name"] == "caller")
        self.assertEqual(len(caller["sites"][0]["targets"]), 3)

    def test_selected_local_and_imported_records_use_the_same_layout(self):
        local = ("@local = internal constant [2 x %record] "
                 "[%record { %tag zeroinitializer, ptr @callback }, "
                 "%record { %tag zeroinitializer, ptr @callback }]\n")
        consumer = self._consumer.replace("@ops = external", local + "@ops = external").replace(
            "%slot = getelementptr [2 x %record], ptr @ops, i64 0,",
            """%c = icmp eq i64 %i, 0
  %table = select i1 %c, ptr @local, ptr @ops
  %slot = getelementptr %record, ptr %table,""")
        array = consumer.replace("getelementptr %record, ptr %table,",
                                 "getelementptr [2 x %record], ptr %table, i64 0,")
        definitions = []
        for source in (consumer, array):
            report, _ = self._run_scc({"a.ll": source, "b.ll": self._producer})
            rows = report["rows"]
            caller = next(r for r in rows if r["name"] == "caller")
            site, = caller["sites"]
            self.assertEqual({(rows[j]["unit"], rows[j]["name"]) for j in site["targets"]},
                             {("a.ll", "callback"), ("b.ll", "callback"), ("b.ll", "other")})
            self.assertEqual(site["imported_tables"][0]["table"], "@ops")
            definitions.append(caller["definition_sha256"])
        self.assertEqual(definitions[0], definitions[1])

    def test_external_table_rejects_incomplete_or_incompatible_definitions(self):
        for old, new in [
            ("dso_local", "internal"), ("dso_local", "weak"), ("constant", "global"),
            ("dso_local", "thread_local"), ("dso_local", "externally_initialized"),
            ("e-p:64:64", "e-p:32:32"), ("%tag = type { i32 }", "%tag = type { i64 }"),
            ("ptr @other", "ptr null"), ("@other()", "@other(i32 %x)"),
        ]:
            with self.subTest(change=new):
                report, stats = self._run_scc({"a.ll": self._consumer,
                                               "b.ll": self._producer.replace(old, new)})
                self.assertEqual(stats["resolved_indirect"], 0)
                self.assertEqual(stats["open_sites"], 1)
                caller = next(r for r in report["rows"] if r["name"] == "caller")
                self.assertIn("write", caller["effects"])

    def test_external_table_rejects_competing_definitions(self):
        for conflict in [self._producer, "@ops = weak global i64 0",
                         "@data = global i32 0\n@ops = alias i32, ptr @data"]:
            with self.subTest(conflict=conflict):
                _, stats = self._run_scc({"a.ll": self._consumer, "b.ll": self._producer,
                                         "c.ll": conflict})
                self.assertEqual(stats["resolved_indirect"], 0)

    def test_table_only_unit_is_a_summary_dependency(self):
        table = self._header + self._table + "declare i32 @callback()\ndeclare i32 @other()\n"
        functions = self._producer.replace(self._table, "").replace("private ", "").replace("internal ", "")

        def scan(source):
            report, stats = self._run_scc({"a.ll": self._consumer, "b.ll": source, "c.ll": functions})
            self.assertEqual(stats["resolved_indirect"], 1)
            caller = next(r for r in report["rows"] if r["name"] == "caller")
            return report["components"][caller["rank"]]["key"]

        # Even a permutation with the same two targets changes the input.
        swapped = table.replace("ptr @other", "ptr @tmp").replace(
            "ptr @callback", "ptr @other").replace("ptr @tmp", "ptr @callback")
        self.assertNotEqual(scan(table), scan(swapped))
        data = table.replace("declare i32 @callback()", "@callback = private global i32 0")
        _, stats = self._run_scc({"a.ll": self._consumer, "b.ll": data, "c.ll": functions})
        self.assertEqual(stats["resolved_indirect"], 0)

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


    def test_selected_array_keeps_all_callback_effects(self):
        ir = """@left = internal constant [2 x ptr] [ptr @quiet, ptr @quiet]
@right = internal constant [2 x ptr] [ptr @quiet, ptr @writer]
@g = global i32 0

define void @quiet() {
entry:
  ret void
}

define void @writer() {
entry:
  store i32 1, ptr @g
  ret void
}

define void @caller(i1 %pick, i64 %index) {
entry:
  %table = select i1 %pick, ptr @left, ptr @right
  %i = and i64 %index, 1
  %slot = getelementptr inbounds ptr, ptr %table, i64 %i
  %fn = load ptr, ptr %slot
  call void %fn()
  ret void
}
"""
        report, stats = self._run_scc({"choice.ll": ir})
        self.assertEqual(stats["resolved_indirect"], 1)
        rows = report["rows"]
        caller = next(r for r in rows if r["name"] == "caller")
        targets = caller["sites"][0]["targets"]
        self.assertEqual({rows[j]["name"] for j in targets}, {"quiet", "writer"})
        self.assertIn("write", caller["effects"])

        for change in ("ptr null", "ptr @missing", "ptr @caller"):
            with self.subTest(change=change):
                report, stats = self._run_scc({"choice.ll": ir.replace("ptr @writer", change)})
                self.assertEqual(stats["open_sites"], 1)
                self.assertEqual(stats["resolved_indirect"], 0)

    def test_two_unit_constant_vs_non_pointer_global_rejected(self):
        unit_a = "@ops = constant [1 x ptr] [ptr @quiet]\n"
        unit_b = "@ops = global i64 0\n"
        amb = indirect.ambiguous_globals([unit_a, unit_b])
        self.assertIn("@ops", amb)
        _, slots, _ = indirect.initializers(unit_a, set(), ambiguous=amb)
        self.assertEqual(slots, {})


class TableAddressTest(unittest.TestCase):
    def resolve(self, ir, owned=()):
        tables = indirect.initializers(ir, owned)
        fn = next(indirect.extract.iter_functions(ir))
        targets = indirect.points_to(fn, tables)
        self.assertEqual(len(targets), 1)
        return next(iter(targets.values()))

    def test_phi_merges_slot_addresses_on_back_edge(self):
        ir = """@ops = internal constant [3 x ptr] [ptr @unused, ptr @first, ptr @second]
define void @loop(i1 %again, ptr %unknown) {
entry:
  %a = getelementptr [3 x ptr], ptr @ops, i64 0, i64 1
  br label %body
body:
  %slot = phi ptr [ %a, %entry ], [ %b, %body ]
  %fn = load ptr, ptr %slot
  call void %fn()
  %b = getelementptr [3 x ptr], ptr @ops, i64 0, i64 2
  br i1 %again, label %body, label %exit
exit:
  ret void
}
"""
        self.assertEqual(self.resolve(ir).initial, {"first", "second"})
        for arm in ("%unknown", "@second", "null"):
            with self.subTest(arm=arm):
                self.assertIsNone(self.resolve(ir.replace("[ %b,", f"[ {arm},")))

    def test_selected_roots_require_compatible_gep_types(self):
        ir = """@a = internal constant [1 x ptr] [ptr @first]
@b = internal constant { ptr } { ptr @second }
define void @call(i1 %pick) {
entry:
  %base = select i1 %pick, ptr @a, ptr @b
  %slot = getelementptr [1 x ptr], ptr %base, i64 0, i64 0
  %fn = load ptr, ptr %slot
  call void %fn()
  ret void
}
"""
        self.assertIsNone(self.resolve(ir))
        self.assertEqual(self.resolve(ir.replace("load ptr, ptr %slot", "load ptr, ptr %base")).initial,
                         {"first", "second"})

    def test_owned_slots_are_read_at_load_time(self):
        ir = """@a = internal global ptr @first
@b = internal global ptr @second
define void @call(i1 %pick, ptr %unknown) {
entry:
  %slot = select i1 %pick, ptr @a, ptr @b
  store ptr @update, ptr %slot
  %fn = load ptr, ptr %slot
  store ptr %unknown, ptr %slot
  call void %fn()
  ret void
}
"""
        owned = {"a", "b"}
        target = self.resolve(ir, owned)
        self.assertEqual(target.initial, {"first", "second"})
        self.assertEqual(target.updates, {"update"})
        self.assertTrue(target.needs_ownership)
        self.assertIsNone(self.resolve(ir, {"a"}))
        self.assertIsNone(self.resolve(ir.replace("store ptr @update", "store ptr %unknown"), owned))


if __name__ == "__main__":
    unittest.main()
