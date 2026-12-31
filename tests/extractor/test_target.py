"""Declarative target conventions and metadata-derived layouts for general C."""
from collections import Counter
from contextlib import closing
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
import extract
import pack
import cache
import summary


class TargetTest(unittest.TestCase):
    def test_optional_conventions_and_validation(self):
        self.assertEqual(pack.target_spec({}), {})
        self.assertEqual(pack.target_spec({"untrusted_addrspaces": [9, 2]}),
                         {"untrusted_addrspaces": [2, 9]})
        for invalid in (None, [], {"unknown": 1}, {"err_ptr_range": [0]},
                        {"err_ptr_range": [8, -8]}, {"err_ptr_range": [True, 4]},
                        {"err_ptr_range": "-8..-1"}, {"stack_limit_bytes": 0},
                        {"stack_limit_bytes": True}, {"stack_limit_bytes": 1.5},
                        {"untrusted_addrspaces": [-1]}, {"untrusted_addrspaces": [2**24]},
                        {"untrusted_addrspaces": [1, 1]}, {"untrusted_addrspaces": [False]}):
            with self.subTest(value=invalid), self.assertRaises(ValueError):
                pack.target_spec(invalid)

    def test_no_implicit_effects(self):
        text = "define void @f() {\n  call void @borrow()\n  ret void\n}\n"
        row = next(summary.summarize(text))
        self.assertEqual(row["status"], "inactive")
        self.assertEqual(row["target"], {})
        self.assertEqual(row["flow_actions"], [])

    def test_target_only_pack(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "target.toml"
            path.write_text("[target]\nerr_ptr_range = [-31, -7]\n")
            rules = summary.load_pack(path)
            self.assertEqual(rules, {("target", "conventions"): {"err_ptr_range": [-31, -7]}})
            row = next(summary.summarize("define void @f() {\n  ret void\n}\n", rules))
            self.assertEqual(row["status"], "inactive")
            self.assertEqual(row["target"]["err_ptr_range"], [-31, -7])

    def test_target_changes_invalidate_receipts(self):
        with tempfile.TemporaryDirectory() as tmp, closing(sqlite3.connect(":memory:")) as db:
            work = Path(tmp)
            path = work / "posix.ll"
            path.write_text("define void @f() {\n  call void @flush()\n  ret void\n}\n")
            config = work / "pack.toml"
            base = '[calls.flush]\nforbid_while = ["busy"]\n'

            def check(target, expected):
                config.write_text(base + target)
                rules = summary.load_pack(config)
                stats = Counter()
                units, public = cache.index(db, [("posix.c", path)], stats, rules)
                todo = list(cache.misses(db, units, public, {}, "checker", None, stats))
                self.assertEqual(len(todo), expected)
                db.executemany("INSERT INTO checked VALUES (?)", [(item[0],) for item in todo])
                return stats

            check("", 1)
            self.assertEqual(check("", 0)["unit_hits"], 1)
            for target in ("[target]\nerr_ptr_range = [-31, -7]\n",
                           "[target]\nuntrusted_addrspaces = [9, 2]\n",
                           "[target]\nstack_limit_bytes = 2048\n"):
                self.assertEqual(check(target, 1)["unit_hits"], 0)
                self.assertEqual(check(target, 0)["unit_hits"], 1)
            check("[target]\nuntrusted_addrspaces = [2, 9]\n", 0)
            check("", 0)

    def test_checker_source_is_part_of_identity(self):
        paths = []
        def fingerprint(items):
            paths.extend(map(str, items))
            return "revision"
        with patch.object(cache, "fingerprint", fingerprint):
            cache.flow_id()
        self.assertIn(str(ROOT / "solver/Solver/Flow.lean"), paths)
        self.assertIn(str(cache.LIB / "Solver/Flow.olean"), paths)

    @unittest.skipUnless(shutil.which("clang"), "requires clang")
    def test_posix_layout_and_projection(self):
        source = r'''
        struct packet { char tag; void *data; long count; short values[3]; };
        extern void pthread_mutex_lock(void *);
        extern void pthread_mutex_unlock(void *);
        long inspect(struct packet *p, void *mutex) {
            pthread_mutex_lock(mutex);
            long n = p->count;
            pthread_mutex_unlock(mutex);
            return n;
        }
        const unsigned long packet_size = sizeof(struct packet);
        const unsigned long count_offset = __builtin_offsetof(struct packet, count);
        const unsigned long count_size = sizeof(((struct packet *)0)->count);
        '''
        import re
        rules = {("calls", "pthread_mutex_lock"): ["acq:owned"],
                 ("calls", "pthread_mutex_unlock"): ["rel:owned"]}
        for target in ("x86_64-linux-gnu", "aarch64-linux-gnu", "i386-linux-gnu"):
            for opt in ("-O0", "-O2"):
                with self.subTest(target=target, opt=opt):
                    text = subprocess.check_output(
                        ["clang", "--target=" + target, opt, "-g", "-S", "-emit-llvm",
                         "-x", "c", "-", "-o", "-"], input=source, text=True)
                    constants = dict((name, int(value)) for name, value in re.findall(
                        r"@(packet_size|count_offset|count_size) = .*constant i[0-9]+ ([0-9]+)", text))
                    layouts = list(extract.iter_layouts(text))
                    record, = [r for r in layouts if r.get("name") == "packet"]
                    self.assertTrue(record["complete"])
                    self.assertEqual(record["size_bits"], constants["packet_size"] * 8)
                    member, = [m for m in record["members"] if m["name"] == "count"]
                    self.assertEqual(member["offset_bits"], constants["count_offset"] * 8)
                    self.assertEqual(member["size_bits"], constants["count_size"] * 8)
                    types = {r["ref"]: r for r in layouts if r["format"] == "dwarf"}
                    self.assertEqual(types[member["type_ref"]]["name"], "long")
                    array, = [m for m in record["members"] if m["name"] == "values"]
                    self.assertEqual(types[array["type_ref"]]["counts"], [3])
                    row, = summary.summarize(text, rules)
                    self.assertEqual(row["status"], "candidate")
                    self.assertEqual(row["flow_actions"], [(0, "acq:owned"), (0, "rel:owned")])

    def test_incomplete_layout_stays_explicit(self):
        text = '''
!1 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "record", size: 64, elements: !2)
!2 = !{!3}
!3 = !DIDerivedType(tag: DW_TAG_inheritance, baseType: !4)
!4 = !DIBasicType(name: "long", size: 64, encoding: DW_ATE_signed)
!5 = !DICompositeType(tag: DW_TAG_structure_type, name: "pending", flags: DIFlagFwdDecl)
!6 = !DICompositeType(tag: DW_TAG_structure_type, name: "unknown_size", size: 64, elements: !7)
!7 = !{!8}
!8 = !DIDerivedType(tag: DW_TAG_member, name: "field", baseType: !4)
'''
        records = {r["name"]: r for r in extract.iter_layouts(text) if "name" in r}
        self.assertFalse(records["record"]["complete"])
        self.assertFalse(records["pending"]["complete"])
        self.assertNotIn("size_bits", records["pending"])
        self.assertFalse(records["unknown_size"]["complete"])
        self.assertNotIn("size_bits", records["unknown_size"]["members"][0])

    @unittest.skipUnless(shutil.which("clang"), "requires clang")
    def test_ir_only_allocation_slots(self):
        source = '''
        struct item { char key; void *p; long count; };
        struct __attribute__((packed)) table { char tag; struct item entries[3]; short last; };
        struct table storage;
        const unsigned long bytes = sizeof(struct table);
        const unsigned long tail = __builtin_offsetof(struct table, last);
        const unsigned long count = __builtin_offsetof(struct table, entries[2].count);
        const unsigned long alignment = _Alignof(struct item);
        '''
        import re
        for target in ("x86_64-linux-gnu", "aarch64-linux-gnu", "i386-linux-gnu"):
            with self.subTest(target=target):
                ir = subprocess.check_output(
                    ["clang", "--target=" + target, "-g0", "-S", "-emit-llvm",
                     "-x", "c", "-", "-o", "-"], input=source, text=True)
                constants = {k: int(n) * 8 for k, n in re.findall(
                    r"@(bytes|tail|count|alignment) = .*constant i\d+ (\d+)", ir)}
                records = {r["ref"]: r for r in extract.iter_layouts(ir)}
                table, item = records["%struct.table"], records["%struct.item"]
                self.assertTrue(table["packed"])
                self.assertEqual(table["size_bits"], constants["bytes"])
                self.assertEqual(table["members"][2]["offset_bits"], constants["tail"])
                self.assertEqual(item["align_bits"], constants["alignment"])
                entries = table["members"][1]
                self.assertEqual(entries["size_bits"], 3 * item["size_bits"])
                self.assertEqual(entries["offset_bits"] + 2 * item["size_bits"]
                                 + item["members"][2]["offset_bits"], constants["count"])

    def test_layout_scope_and_unknown_slots(self):
        text = '''target datalayout = "e-p7:32:32-i64:64"
%"record,one" = type { i8, ptr addrspace(7), i64 }
%missing = type { %external }
%cycle = type { %cycle }
%variable = type { <vscale x 2 x i64> }
'''
        first, *unknown = extract.iter_layouts(text)
        self.assertEqual(first["ref"], '%"record,one"')
        self.assertEqual([m["offset_bits"] for m in first["members"]], [0, 32, 64])
        self.assertEqual(first["size_bits"], 128)
        for row in unknown:
            self.assertNotIn("size_bits", row)
            self.assertNotIn("members", row)
        changed = next(extract.iter_layouts(text.replace("p7:32:32", "p7:64:64")))
        self.assertEqual(changed["size_bits"], 192)

    def test_no_debug_layout_guessing(self):
        text = "%item = type { i8, ptr, i64 }\ndefine void @f() {\n  ret void\n}\n"
        self.assertEqual(list(extract.iter_layouts(text)), [
            {"format": "llvm", "ref": "%item", "body": "{ i8, ptr, i64 }"}])

    def test_extractor_accepts_target_only_pack_and_streams_layouts(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work / "compile_commands.json").write_text(json.dumps([{"file": "entry.c"}]))
            (work / "entry.c.ll").write_text("%item = type { i32 }\ndefine void @f() {\n  ret void\n}\n")
            config = work / "rules.toml"
            config.write_text("[target]\nstack_limit_bytes = 2048\n")
            report, layouts = work / "report.json", work / "layouts.jsonl"
            subprocess.run([sys.executable, str(ROOT / "extractor/llvm/extract.py"),
                            "--build-dir", str(work), "--work-dir", str(work), "--ir-only",
                            "--pack", str(config), "--json", str(report),
                            "--layout-jsonl", str(layouts)], check=True, capture_output=True)
            self.assertEqual(json.loads(report.read_text())["target"], {"stack_limit_bytes": 2048})
            self.assertEqual(json.loads(layouts.read_text())["source"], "entry.c")
            config.write_text("[target]\nstack_limit_bytes = false\n")
            result = subprocess.run([sys.executable, str(ROOT / "extractor/llvm/extract.py"),
                                     "--build-dir", str(work), "--pack", str(config)],
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("target.stack_limit_bytes", result.stderr)

    def test_flow_cli_uses_the_same_projection(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work / "entry.ll").write_text(
                "define void @f() {\n  call void @borrow()\n  call void @give_back()\n  ret void\n}\n")
            config = work / "rules.toml"
            config.write_text('[calls.borrow]\nacquire = "item"\n'
                              '[calls.give_back]\nrelease = "item"\n')
            report, output = work / "report.json", work / "shards"
            subprocess.run([sys.executable, str(ROOT / "solver/flow/solve.py"),
                            "--work-dir", str(work), "--pack", str(config), "--json", str(report),
                            "--emit-lean", str(output)], check=True, capture_output=True)
            self.assertEqual(json.loads(report.read_text())["certified"], 1)
            subprocess.run(["lean", "-j1", str(output / "Shard0.lean")], cwd=ROOT,
                           env=dict(os.environ, LEAN_PATH=str(cache.LIB)), check=True, capture_output=True)


if __name__ == "__main__":
    unittest.main()
