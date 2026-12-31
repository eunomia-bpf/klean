"""Run after lake build with python3 -m unittest discover -s tests/extractor."""
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
sys.path.insert(0, str(ROOT / "solver" / "isa"))
import cache as cache
import summary as summary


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
        self.default_pack = self.work / "default.toml"
        self.default_pack.write_text('''
[calls.borrow]
acquire = "item"
[calls.give_back]
release = "item"
[calls.begin_section]
acquire = "busy"
[calls.end_section]
release = "busy"
[calls.wait]
forbid_while = ["busy"]
[calls.pause]
forbid_while = ["busy"]
[functions.helper]
exit = ["item"]
[functions.take]
exit = ["item"]
[functions.drop]
entry = ["item"]
''')

    def run_cache(self, *args, rc=0):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            argv = ["--work-dir", self.work, "--cache", self.work / "cache.db",
                    "--graph-jsonl", self.graph,
                    *([] if "--pack" in args else ["--pack", self.default_pack]), *args]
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
declare void @wait()
declare void @maybe()
define void @caller() personality ptr @personality {
  call void @wait()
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
        self.assertEqual([e["callee"] for e in edges], ["wait", "maybe"])

    def test_incremental_contracts(self):
        self.a.write_text(function("caller", "helper", "wait") + function("other", "pause"))
        self.b.write_text(function("helper", "borrow"))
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
            self.b.write_text(function("helper", "pause", "borrow"))
            self.assertEqual(check("helper")["unit_hits"], 1)
            self.b.write_text(function("helper", "give_back"))
            self.default_pack.write_text(self.default_pack.read_text().replace(
                '[functions.helper]\nexit = ["item"]', '[functions.helper]\nentry = ["item"]'))
            check("helper", "caller")
            self.assertEqual(self.rows["b.ll", "helper"]["contract"], {"entry": ["item"], "exit": []})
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
        a = function("a", "b", "pause")
        b = function("b", "a", "pause")
        self.a.write_text(a + b)
        with patch.object(cache, "verify") as verify:
            self.assertEqual(self.run_cache()["checked"], 2)
            self.a.write_text(a.replace("pause", "wait") + b)
            stats = self.run_cache()
            self.assertEqual((stats["hits"], stats["checked"]), (1, 1))
            self.assertEqual(verify.call_args.args[0][0][2], "a")

    def test_inconclusive(self):
        self.a.write_text(function("bad", "begin_section", "wait", "end_section") + '''
define void @loop() {
entry:
  call void @borrow()
  br label %entry
}
define void @missing() {
  call void @wait()
  br label %gone
}
''')
        with patch.object(cache, "verify", side_effect=AssertionError):
            stats = self.run_cache()
        self.assertEqual(stats["candidate"], 0)
        self.assertEqual(stats["forbidden-held"], 1)
        self.assertEqual(stats["state-conflict"], 1)
        self.assertEqual(stats["unsupported"], 1)

    def test_failed_shard_retried(self):
        self.a.write_text(function("good", "wait") + function("retry", "pause"))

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

    def test_pack_contracts_and_order(self):
        pack = self.work / "rules.toml"
        pack.write_text("""
[calls.borrow]
forbid_while = ["buffer"]
acquire = "buffer"
[calls.write]
requires = ["buffer"]
[calls.flush]
forbid_while = ["buffer"]
[calls.give_back]
requires = ["buffer"]
release = "buffer"
[functions.start]
exit = ["buffer"]
[functions.stop]
entry = ["buffer"]
""")
        self.a.write_text(
            function("ok", "borrow", "write", "give_back", "flush")
            + function("early", "write", "borrow", "give_back")
            + function("overlap", "borrow", "flush", "give_back")
            + function("twice", "borrow", "borrow", "give_back")
            + function("start", "borrow") + function("stop", "give_back")
            + function("missing", "give_back") + function("leak", "borrow")
            + function("untouched", "wait"))
        stats = self.run_cache("--pack", pack)
        self.assertEqual(stats["checked"], 3)
        self.assertEqual(stats["missing-required"], 2)
        self.assertEqual(stats["forbidden-held"], 2)
        self.assertEqual(stats["exit-conflict"], 1)
        self.assertEqual(self.rows["a.ll", "start"]["contract"]["exit"], ["buffer"])
        self.assertEqual(self.rows["a.ll", "stop"]["contract"]["entry"], ["buffer"])
        self.assertEqual(self.rows["a.ll", "untouched"]["status"], "inactive")
        self.assertEqual(self.run_cache("--pack", pack)["hits"], 3)

    def test_nested_resources(self):
        pack = self.work / "rules.toml"
        pack.write_text("""[calls.take]
acquire = "resource"
[calls.drop]
release = "resource"
[calls.pause]
forbid_while = ["resource"]
""")
        self.a.write_text(
            function("balanced", "take", "take", "drop", "drop") +
            function("outer_leak", "take", "take", "drop") +
            function("outer_guard", "take", "take", "drop", "pause", "drop"))
        stats = self.run_cache("--pack", pack)
        self.assertEqual(stats["checked"], 1)
        self.assertEqual(self.rows["a.ll", "balanced"]["status"], "candidate")
        self.assertEqual(self.rows["a.ll", "outer_leak"]["status"], "exit-conflict")
        self.assertEqual(self.rows["a.ll", "outer_guard"]["status"], "forbidden-held")
        warm = self.run_cache("--pack", pack)
        self.assertEqual(warm["hits"], 1)
        self.assertEqual(warm["checked"], 0)

    def test_pack_assembly_and_callbr(self):
        pack = self.work / "rules.toml"
        pack.write_text("""
[asm.x86Cli]
acquire = "masked"
[asm.armIrqMask]
acquire = "masked"
[asm.x86Sti]
release = "masked"
[asm.armIrqUnmask]
release = "masked"
[calls.inspect]
requires = ["masked"]
[calls.indirect]
forbid_while = ["masked"]
""")
        for path, arch, mask, unmask in (
                (self.a, "x86_64", "cli", "sti"),
                (self.b, "aarch64", "msr daifset, #2", "msr daifclr, #2")):
            path.write_text(f'''target triple = "{arch}-linux-gnu"
define void @f(ptr %cb) {{
  call void asm sideeffect "{mask}", ""()
  call void %cb()
  callbr void asm sideeffect "", "!i"() to label %fall [label %skip]
fall:
  call void @inspect()
  br label %join
skip:
  call void @inspect()
  br label %join
join:
  call void asm sideeffect "{unmask}", ""()
  ret void
}}
''')
        stats = self.run_cache("--pack", pack)
        self.assertEqual((stats["checked"], stats["indirect_calls"]), (2, 2))
        for unit in ("a.ll", "b.ll"):
            self.assertEqual(self.rows[unit, "f"]["flow_actions"],
                             [[0, "acq:masked"], [1, "req:masked"],
                              [2, "req:masked"], [3, "rel:masked"]])
        self.a.write_text(self.a.read_text().replace("x86_64", "aarch64"))
        stats = self.run_cache("--pack", pack)
        self.assertEqual((stats["hits"], stats["missing-required"]), (1, 1))
        self.b.write_text(self.b.read_text().replace("%cb()", "@indirect()"))
        self.assertEqual(self.run_cache("--pack", pack)["forbidden-held"], 1)

    def test_pack_cache_selection(self):
        self.a.write_text(function("a", "read", "b") + function("other", "read"))
        self.b.write_text(function("b", "read", "extra"))
        pack = self.work / "rules.toml"
        base = '[calls.read]\nforbid_while = ["busy"]\n'

        def run(extra, units, hits, checked):
            pack.write_text(base + extra)
            stats = self.run_cache("--pack", pack)
            self.assertEqual((stats["unit_hits"], stats["hits"], stats["checked"]),
                             (units, hits, checked))

        with patch.object(cache, "verify"), patch.object(cache, "checker_id", return_value="v"):
            self.assertEqual(self.run_cache()["inactive"], 3)
            run("", 0, 0, 3)
            run('[calls.unused]\nacquire = "extra"', 2, 3, 0)
            # A new guard affects the local proof but leaves the interface intact.
            run('[calls.extra]\nforbid_while = ["busy"]', 1, 2, 1)
            # An interface change affects the direct caller in another unit.
            run('[calls.extra]\nacquire = "item"\n[functions.b]\nexit = ["item"]', 1, 1, 2)
            run("", 2, 3, 0)
            self.assertEqual(self.run_cache()["inactive"], 3)

    def test_asm_global_bindings_and_effective_actions(self):
        pack = self.work / "pack.toml"
        for name in ("alpha", "beta"):
            (self.work / f"{name}.ll").write_text(f'''target triple = "x86_64-linux-gnu"
@{name} = external global i32
define void @{name}_inc() {{
  call void asm sideeffect "incl %gs:$0", "=*m,*m"(ptr elementtype(i32) @{name}, ptr elementtype(i32) @{name})
  ret void
}}
''')

        def replay(symbol, expected, resource="pinned"):
            binding = f'[asm_globals]\n{symbol} = "preempt"\n' if symbol else ""
            pack.write_text(binding + f'''[asm.preemptInc]
forbid_while = ["{resource}"]
[asm.unknown]
forbid_while = ["other"]
''')
            stats = self.run_cache("--pack", pack)
            self.assertEqual((stats["unit_hits"], stats["hits"], stats["checked"]), expected)
            for name in ("alpha", "beta"):
                row = self.rows[f"{name}.ll", f"{name}_inc"]
                kind = resource if name == symbol else "other"
                self.assertEqual(row["flow_actions"], [[0, "ban:" + kind]])

        replay(None, (0, 0, 2))
        replay("alpha", (1, 1, 1))
        replay("alpha", (2, 2, 0))
        replay("alpha", (1, 1, 1), "busy")
        replay("beta", (1, 1, 1))
        replay("unused", (2, 2, 0))
        replay(None, (2, 2, 0))

    def test_invalid_pack(self):
        pack = self.work / "rules.toml"
        for text in ("", '[asm_globals]\ndepth = "preempt"', "[unknown]",
                     "[calls.foo]", "[calls.foo]\nrequire = ['x']",
                     "[functions.f]\nentry = 'lock'", "[calls.foo]\nrequires = [1]",
                     "[asm.x86Cli]\nacquire = ''", "[calls.f]\nrelease = ['x']"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                pack.write_text(text)
                summary.load_pack(pack)

    def test_lean_rejects_bad_guards(self):
        # Both CFGs are balanced. Only the guard at the given position fails.
        for actions in (["req:item", "acq:item", "rel:item", "ret"],
                        ["acq:item", "ban:item", "rel:item", "ret"]):
            cfg = dict(n=1, entry=0, edges=[], actions=[(0, a) for a in actions])
            proof = [cfg, [[]], [], []]
            code = cache.HEADER + summary.render(0, proof)
            result = subprocess.run(["lean", "-j1", "--stdin"], input=code, text=True,
                                    cwd=ROOT, env=dict(os.environ, LEAN_PATH=str(cache.LIB)),
                                    capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("false", result.stdout)

    def test_guard_soundness(self):
        cfg = dict(n=2, entry=0, edges=[(0, 1), (1, 1)],
                   actions=[(0, "ban:item"), (0, "acq:item"), (1, "req:item")])
        proof = [cfg, [[], ["item"]], [], []]
        code = "import Klean.AxiomGate\n" + cache.HEADER + summary.render(0, proof) + """
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  for decl in [``EnvSpec.Flow.check_sound, ``cert_0] do
    unless Klean.constantOk env decl do throwError "unexpected dependencies in {decl}"
"""
        subprocess.run(["lean", "-j1", "--stdin"], input=code, text=True, check=True,
                       cwd=ROOT, env=dict(os.environ, LEAN_PATH=str(cache.LIB)))

    def test_lean_replay(self):
        self.a.write_text(function("take", "borrow") + function("drop", "give_back"))
        stats = self.run_cache("--shard-size", "1")
        self.assertEqual((stats["checked"], stats["shards"]), (2, 2))
        graph = self.graph.read_bytes()
        stats = self.run_cache()
        self.assertEqual((stats["hits"], stats["shards"]), (2, 0))
        self.assertEqual(self.graph.read_bytes(), graph)


if __name__ == "__main__":
    unittest.main()
