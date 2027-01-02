"""Indirect LLVM call operands, optional target sets and local proof reuse."""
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
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
sys.path.insert(0, str(ROOT / "solver" / "isa"))
import cache as cache
import extract as extract


IR = '''declare i64 @indirect(i64)
declare i64 @other(i64)
define i64 @dispatch(ptr %cb, i64 %v) {
entry:
  %a = call i64 %cb(i64 %v), !callees !0
  %b = call i64 @indirect(i64 %a)
  %c = call i64 %cb(i64 %b)
  ret i64 %c
}
!0 = !{ptr @indirect, ptr @other}
'''


class Calls(unittest.TestCase):
    def test_argument_groups(self):
        cases = [
            ('tail call dereferenceable(8) ptr (ptr, ...) %cb(ptr @"x)y", i32 7)', '%cb', 2),
            ('call void %"cb@fake("(ptr @x) [ "deopt"(i32 1) ]', '%"cb@fake("', 1),
            ('call %pair (i32, ...) @make(i32 5)', '@make', 1),
            ('call void @"a(b)"()', '@"a(b)"', 0),
            ('call i32 inttoptr (i64 42 to ptr)()', 'inttoptr (i64 42 to ptr)', 0),
            ('call void null()', 'null', 0),
        ]
        for text, operand, argc in cases:
            with self.subTest(text=text):
                ins = extract.parse_one_insn(text)
                self.assertEqual(ins["operand"], operand)
                self.assertEqual(ins["indirect"], not operand.startswith("@"))
                self.assertEqual(len(ins["args"]), argc)
        for text in ("call i32 %cb(i32 1", "call void inttoptr (i64 42 to ptr)"):
            self.assertEqual(extract.parse_one_insn(text)["op"], "extram")

    def test_debug_calls(self):
        """Debug records before LLVM 19 are calls and must not hide real ones."""
        import scc_summary
        ir = '''define i32 @f(ptr %p) {
  tail call void @llvm.dbg.value(metadata ptr %p, metadata !1, metadata !DIExpression()), !dbg !2
  %r = tail call i32 @g(ptr %p)
  call void @llvm.dbg.declare(metadata ptr %p, metadata !1, metadata !DIExpression()), !dbg !2
  ret i32 %r
}
'''
        fn, = extract.iter_functions(ir)
        self.assertEqual([i["op"] for _, _, i in extract.instructions(fn)], ["call", "ret"])
        self.assertEqual(scc_summary.call_info(fn, {}),
                         [("@g", ["ccc", ["i32", []], ["ptr", []]], False)])
        for name in ("@llvm.dbg.valueless", "@other.llvm.dbg.value"):
            self.assertEqual(extract.parse_one_insn(f"call void {name}(ptr %p)")["op"], "call")

    def test_invoke(self):
        ir = '''define void @f(ptr %p) {
  invoke void %p(i32 1)
          to label %ok unwind label %err, !callees !3
ok:
  ret void
err:
  unreachable
}
!3 = distinct !{null, ptr @"a,b"}
'''
        fn, = extract.parse_ll(ir)
        invoke, = fn["blocks"][0][1]
        self.assertEqual((invoke["op"], invoke["operand"], invoke["args"]), ("invoke", "%p", ["1"]))
        self.assertEqual(invoke["callees"], (None, '"a,b"'))

    def test_metadata_scope_and_fingerprints(self):
        def first(ir):
            return extract.parse_ll(ir)[0]["blocks"][0][1][0]

        for node, expected in [('!{}', ()), ('!{null}', (None,)),
                               ('!{ptr @a, ptr @b}', ('a', 'b')),
                               ('!{ptr @a, i32 4}', None)]:
            ir = IR.replace('!{ptr @indirect, ptr @other}', node)
            self.assertEqual(first(ir).get("callees"), expected)
        self.assertNotIn("callees", first(IR.split("!0 =")[0]))
        spoof = IR.replace('%cb(i64 %v), !callees !0', '%"a, !callees !0"(i64 %v)')
        self.assertNotIn("callees", first(spoof))
        variants = [IR, IR.replace("%cb", "%alt"), IR.replace("%cb(", "@indirect("),
                    IR.replace("ptr @other", "ptr @changed")]
        self.assertEqual(len({extract.canon_fn(extract.parse_ll(s)[0]) for s in variants}), 4)

    def test_report_and_lean(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            entry = {"file": "sub/source.c"}
            (work / "compile_commands.json").write_text(json.dumps([entry]))
            Path(extract.ll_path(work, entry)).write_text(IR)
            report, lean = work / "report.json", work / "Calls.lean"
            subprocess.run([sys.executable, extract.__file__, "--ir-only", "--build-dir", work,
                            "--work-dir", work, "--json", report, "--emit-lean", lean], check=True)
            calls = json.loads(report.read_text())["calls"]
            self.assertEqual([c["callee"] for c in calls], [None, "indirect", None])
            self.assertEqual([c["operand"] for c in calls], ["%cb", "@indirect", "%cb"])
            self.assertEqual([c["callees"] for c in calls], [["indirect", "other"], None, None])
            for i, call in enumerate(calls):
                self.assertEqual((call["source"], call["caller"], call["block"], call["index"]),
                                 (entry["file"], "dispatch", "entry", i))
            with lean.open("a") as out:
                out.write("""
open Extracted Klean.Llvm
#guard match fn_dispatch.blocks with
  | [{body := [{body := .call a, ..}, {body := .call b, ..}, {body := .call c, ..}], ..}] =>
    a.callee == .indirect (.reg "cb") && b.callee == .fn "indirect" &&
    c.callee == a.callee && a.args == [.reg "v"] && c.args == [.reg "b"]
  | _ => false
""")
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)

    def test_candidate_invalidation(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            graph = work / "graph.jsonl"
            specs = work / "specs.json"
            source = work / "a.ll"
            provider = work / "b.ll"
            source.write_text('''define internal void @local() {
  ret void
}
define void @caller(ptr %cb) {
  call void @checkpoint()
  call void %cb(), !callees !0
  call void %cb(), !callees !0
  call void %cb()
  ret void
}
define void @unrelated() {
  call void @checkpoint()
  ret void
}
!0 = distinct !{null, ptr @local, ptr @shared, ptr @external}
''')
            provider.write_text("define void @local() {\n  ret void\n}\n")
            specs.write_text("{}")
            pack = work / "rules.toml"
            pack.write_text('[calls.checkpoint]\nforbid_while = ["busy"]\n')

            def check(*expected):
                argv = ["--work-dir", work, "--cache", work / "cache.db", "--specs", specs,
                        "--graph-jsonl", graph, "--pack", pack]
                out = io.StringIO()
                with patch.object(cache, "verify") as verify, contextlib.redirect_stdout(out):
                    self.assertEqual(cache.main(list(map(str, argv))), 0)
                submitted = [item[2] for call in verify.call_args_list for item in call.args[0]]
                self.assertCountEqual(submitted, expected)
                stats = json.loads(out.getvalue())
                self.assertEqual(stats["indirect_calls"], 3)
                self.assertEqual(stats["checked"] + stats["hits"], stats["candidate"])
                rows = map(json.loads, graph.read_text().splitlines())
                edges = next(r["calls"] for r in rows if r["name"] == "caller")
                annotated, unknown = [e for e in edges if e["kind"] == "indirect"]
                self.assertEqual((annotated["count"], unknown["count"]), (2, 1))
                self.assertEqual(annotated["operand"], "%cb")
                self.assertIsNone(unknown["candidates"])
                return annotated["candidates"]

            candidates = check("caller", "unrelated")
            self.assertIsNone(candidates[0])
            self.assertEqual(candidates[1]["targets"], ["a.ll"])
            self.assertEqual(candidates[2]["kind"], "external")
            self.assertEqual(check(), candidates)
            specs.write_text('{"external":"v2"}')
            check("caller")
            specs.write_text('{"external":"v2","unused":"v1"}')
            check()
            definition = "define void @shared() {\n  ret void\n}\n"
            provider.write_text(definition)
            self.assertEqual(check("caller")[2]["targets"], ["b.ll"])
            provider.write_text(definition.replace("  ret", "  call void @checkpoint()\n  ret"))
            check("caller", "shared")
            (work / "c.ll").write_text(definition)
            self.assertEqual(check("caller")[2]["kind"], "ambiguous")
            source.write_text(source.read_text().replace("ptr @external", "ptr @alternate"))
            check("caller")
            check()


if __name__ == "__main__":
    unittest.main()
