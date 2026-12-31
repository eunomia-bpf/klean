"""Run after lake build with python3 -m unittest discover -s tests/extractor."""
import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import kernel_cache as cache
import kernel_summary as summary


def function(name, *callees, local=False):
    calls = "".join(f"  call void @{callee}()\n" for callee in callees)
    linkage = "internal " if local else ""
    return f"define {linkage}void @{name}() {{\n{calls}  ret void\n}}\n"


class CacheTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.graph = self.work / "graph.jsonl"
        self.a = self.work / "a.ll"
        self.b = self.work / "b.ll"

    def run_cache(self, *args, rc=0):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            argv = ["--work-dir", self.work, "--cache", self.work / "cache.db",
                    "--graph-jsonl", self.graph, *args]
            status = cache.main(list(map(str, argv)))
        self.assertEqual(status, rc)
        self.rows = {(r["unit"], r["name"]): r for r in
                     map(json.loads, self.graph.read_text().splitlines())}
        return json.loads(out.getvalue())

    def test_graph(self):
        path = self.work / "dir" / "a.ll"
        path.parent.mkdir()
        path.write_text(function("same", local=True) + function("shared"))
        self.b.write_text(function("shared") + function("other", "same"))
        self.a.write_text(function("same", local=True) + function('"a-b"') + '''
define void @f(ptr %cb) {
  call void @same()
  call void @same()
  call void @shared()
  call void %cb()
  call void @indirect()
  call void @"a-b"()
  call void asm sideeffect "cli", ""()
  ret void
}
''')
        with patch.object(cache, "checker_id", side_effect=AssertionError):
            stats = self.run_cache("--graph-only")
        self.assertEqual(stats["functions"], 7)
        edges = {e["callee"]: e for e in self.rows["a.ll", "f"]["calls"]}
        self.assertEqual(len(edges), 5)
        self.assertEqual(edges["same"]["targets"], ["a.ll"])
        self.assertEqual(edges["same"]["count"], 2)
        self.assertEqual(edges["shared"]["kind"], "ambiguous")
        self.assertEqual(edges["shared"]["targets"], ["b.ll", "dir/a.ll"])
        self.assertEqual(edges[None]["kind"], "indirect")
        self.assertEqual(edges["indirect"]["kind"], "external")
        self.assertEqual(edges['"a-b"']["kind"], "direct")
        self.assertEqual(self.rows["b.ll", "other"]["calls"][0]["kind"], "external")
        self.assertEqual(self.rows["dir/a.ll", "same"]["calls"], [])

    def test_compile_database(self):
        db = self.work / "compile_commands.json"
        files = [{"file": x} for x in ("src/a.c", "src/b.S")]
        db.write_text(json.dumps(files))
        self.b.write_text(function("stale"))
        args = ("--build-dir", self.work, "--graph-only")
        with self.assertRaises(FileNotFoundError):
            self.run_cache(*args)
        (self.work / "src_a.c.ll").write_text(function("current"))
        self.run_cache(*args)
        self.assertEqual(list(self.rows), [("src/a.c", "current")])
        db.write_text(json.dumps(files + [{"file": "src_a.c"}]))
        with self.assertRaisesRegex(ValueError, "nonunique"):
            self.run_cache(*args)

    def test_other_call_forms(self):
        self.a.write_text('''
declare i32 @personality(...)
declare void @schedule()
declare void @maybe()
define void @caller() personality ptr @personality {
  call void @schedule()
  invoke void @maybe() to label %ok unwind label %err
ok:
  callbr void asm sideeffect "", "!i"() to label %done [label %skip]
skip:
  unreachable
err:
  %caught = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %caught
done:
  ret void
}
''')
        stats = self.run_cache("--graph-only")
        self.assertEqual(stats["unsupported"], 1)
        edges = self.rows["a.ll", "caller"]["calls"]
        self.assertEqual([e["callee"] for e in edges], ["schedule", "maybe"])

    def test_incremental_contracts(self):
        self.a.write_text(function("caller", "helper", "schedule") + function("other", "msleep"))
        self.b.write_text(function("helper", "mutex_lock"))
        seen = []

        def record(chunk, memory):
            self.assertEqual(memory, 3328)
            seen.extend(item[2] for item in chunk)

        def check(*names, args=()):
            seen.clear()
            stats = self.run_cache(*args)
            self.assertCountEqual(seen, names)
            self.assertEqual(stats["checked"] + stats["hits"], stats["candidate"])
            return stats

        with patch.object(cache, "verify", record), patch.object(cache, "checker_id", return_value="v1"):
            check("caller", "helper", "other")
            self.assertEqual(check(args=("--shard-size", "1"))["unit_hits"], 2)
            self.b.write_text(function("helper", "msleep", "mutex_lock"))
            self.assertEqual(check("helper")["unit_hits"], 1)
            self.b.write_text(function("helper", "mutex_unlock"))
            check("helper", "caller")
            self.assertEqual(self.rows["b.ll", "helper"]["contract"], {"entry": ["mutex"], "exit": []})
            self.b.unlink()
            check("caller")
            specs = self.work / "specs.json"
            specs.write_text('{"helper": "v2"}')
            check("caller", args=("--specs", specs))
            check()
            with patch.object(cache, "checker_id", return_value="v2"):
                check("caller", "other")

    def test_ir_hash(self):
        def fingerprint(ir):
            return next(summary.summarize(ir))["ir_hash"]

        base = '''target triple = "x86_64-linux-gnu"
define void @f() #0 {
  fence acquire
  ret void
}
attributes #0 = { noinline }
'''
        for old, new in [("acquire", "release"), ("noinline", "alwaysinline"),
                         ("x86_64", "aarch64"), ("void @f()", "void @f(i64 %v)")]:
            self.assertNotEqual(fingerprint(base), fingerprint(base.replace(old, new)))
        with self.assertRaisesRegex(ValueError, "unterminated"):
            fingerprint(base.split("}")[0])

    def test_one_definition_changed_in_recursive_unit(self):
        a = function("a", "b", "msleep")
        b = function("b", "a", "msleep")
        self.a.write_text(a + b)
        with patch.object(cache, "verify") as verify:
            self.assertEqual(self.run_cache()["checked"], 2)
            self.a.write_text(a.replace("msleep", "schedule") + b)
            stats = self.run_cache()
            self.assertEqual((stats["hits"], stats["checked"]), (1, 1))
            self.assertEqual(verify.call_args.args[0][0][2], "a")

    def test_inconclusive(self):
        self.a.write_text(function("bad", "spin_lock", "schedule", "spin_unlock") + '''
define void @loop() {
entry:
  call void @mutex_lock()
  br label %entry
}
define void @missing() {
  call void @schedule()
  br label %gone
}
''')
        with patch.object(cache, "verify", side_effect=AssertionError):
            stats = self.run_cache()
        self.assertEqual(stats["candidate"], 0)
        self.assertEqual(stats["sleep-in-atomic"], 1)
        self.assertEqual(stats["state-conflict"], 1)
        self.assertEqual(stats["unsupported"], 1)

    def test_failed_shard_retried(self):
        self.a.write_text(function("good", "schedule") + function("retry", "msleep"))

        def reject(chunk, memory):
            if chunk[0][2] == "retry":
                raise subprocess.CalledProcessError(1, "lean")

        with patch.object(cache, "verify", reject), contextlib.redirect_stderr(io.StringIO()):
            stats = self.run_cache("--shard-size", "1", rc=1)
        self.assertEqual((stats["failed_shards"], stats["checked"]), (1, 1))
        with patch.object(cache, "verify") as verify:
            stats = self.run_cache("--jobs", "1")
            self.assertEqual(verify.call_args.args[0][0][2], "retry")
            self.assertEqual(verify.call_args.args[1], 6656)
            self.assertEqual(stats["hits"], 1)

    def test_lean_replay(self):
        self.a.write_text(function("take", "mutex_lock") + function("drop", "mutex_unlock"))
        stats = self.run_cache("--shard-size", "1")
        self.assertEqual((stats["checked"], stats["shards"]), (2, 2))
        graph = self.graph.read_bytes()
        stats = self.run_cache()
        self.assertEqual((stats["hits"], stats["shards"]), (2, 0))
        self.assertEqual(self.graph.read_bytes(), graph)


if __name__ == "__main__":
    unittest.main()
