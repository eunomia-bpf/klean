"""Edge-specific resource acquisition on Clang and textual IR."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
import cache
import extract
import summary
import verify_bridge


def routine(ty, test, success="t"):
    arms = "%yes, label %no" if success == "t" else "%no, label %yes"
    return f'''target datalayout = "e-p:64:64-p7:32:32"
define void @visit() {{
  %r = call {ty} @take()
  {test}
  br i1 %ok, label {arms}
yes:
  call void @use()
  call void @drop()
  br label %no
no:
  ret void
}}
'''


class Conditional(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.pack = self.work / "rules.toml"

    def rules(self, on, bounds="[-31, -1]"):
        self.pack.write_text(f'''
[target]
err_ptr_range = {bounds}
[calls.take]
cond_acquire = {{on = "{on}", resource = "owned"}}
[calls.use]
requires = ["owned"]
[calls.drop]
release = "owned"
''')
        return summary.load_pack(self.pack)

    def test_polarity_and_joins(self):
        for on, ty, test, arm in (
                ("zero", "i32", "ne i32 %r, 0", "f"),
                ("nonzero", "i8", "ne i8 0, %r", "t"),
                ("nonnull", "ptr", "eq ptr null, %r", "f"),
                ("not_is_err", "ptr", "ugt ptr %r, inttoptr (i64 -32 to ptr)", "f"),
                ("not_is_err", "ptr", "ugt ptr inttoptr (i64 -31 to ptr), %r", "t"),
                ("not_is_err", "ptr addrspace(7)",
                 "ult ptr addrspace(7) %r, inttoptr (i32 -31 to ptr addrspace(7))", "t")):
            with self.subTest(on=on, test=test):
                rules = self.rules(on)
                text = routine(ty, "%ok = icmp " + test, arm)
                row, = summary.summarize(text, rules)
                self.assertEqual(row["status"], "candidate")
                cfg = row["proof"][0]
                self.assertEqual(cfg["edges"], [(0, 2), (0, 3), (1, 2), (3, 1)])
                self.assertIn((3, "acq:owned"), cfg["actions"])
                self.assertEqual(row["conditional_edges"][0]["arm"], arm)
                self.assertEqual(verify_bridge.lower(extract.parse_ll(text)[0], rules)[0], cfg)
                inverted = routine(ty, "%ok = icmp " + test, "t" if arm == "f" else "f")
                self.assertIsNone(next(summary.summarize(inverted, rules))["proof"])
        direct = routine("i1", "").replace("br i1 %ok", "br i1 %r")
        self.assertEqual(next(summary.summarize(direct, self.rules("nonzero")))["status"], "candidate")
        shared = direct.replace("  %r =", "  br i1 true, label %check, label %yes\ncheck:\n  %r =")
        self.assertIsNone(next(summary.summarize(shared, self.rules("nonzero")))["proof"])

    def test_unsupported_does_not_drop_an_effect(self):
        rules = self.rules("not_is_err")
        text = routine("ptr", "%ok = icmp uge ptr %r, inttoptr (i64 -31 to ptr)", "f")
        stored = text.replace("  %ok =", "  %p = alloca ptr\n  store ptr %r, ptr %p\n  %ok =")
        self.assertEqual(next(summary.summarize(stored, rules))["status"], "candidate")
        for ir in (text.replace("-31", "-30"), text.replace("i64", "i32"),
                   text.replace("uge", "sge"), text.replace("%ok =", "call void @use()\n  %ok ="),
                   text.replace("%r,", "null,"), text.replace("br i1 %ok", "br i1 true"),
                   text.replace("%no, label %yes", "%no, label %no"),
                   routine("ptr addrspace(7)", "%ok = icmp uge ptr addrspace(7) %r, "
                           "inttoptr (i32 -31 to ptr addrspace(7))", "f")
                   .replace("p7:32:32", "p7:32:32-ni:7")):
            row, = summary.summarize(ir, rules)
            self.assertEqual(row["status"], "unsupported-condition")
            self.assertIsNone(row["proof"])
            with self.assertRaisesRegex(ValueError, "conditional"):
                verify_bridge.lower(extract.parse_ll(ir)[0], rules)
        for bounds in ("[-31, -2]", "[-32, -1]"):
            self.assertIsNone(next(summary.summarize(text, self.rules("not_is_err", bounds)))["proof"])

    def test_pack_validation(self):
        good = '[calls.take]\ncond_acquire = { on="zero", resource="slot" }\n'
        for invalid in (good.replace("zero", "maybe"), good.replace("zero", "not_is_err"),
                        good.replace("calls", "asm"), good.replace("slot", ""),
                        good + 'acquire="slot"\n',
                        good.replace('resource="slot"', "extra=1")):
            self.pack.write_text(invalid)
            with self.assertRaises(ValueError):
                summary.load_pack(self.pack)

    def test_quoted_callbr_and_complete_transfer(self):
        call = '''callbr void asm sideeffect " to label %fake", "!i,!i"()
          to label %"fall through" [label %"a, b", label %"to label ]"]'''
        text = '''define void @visit() {
  ''' + call + '''
"fall through":
  ret void
"a, b":
  ret void
"to label ]":
  ret void
}
'''
        fn, = extract.parse_ll(text)
        self.assertEqual(summary.flow.cfg_of_fn(fn)["edges"], [(0, 1), (0, 2), (0, 3)])
        rules = {("functions", "visit"): [[], []]}
        for bad in (call.replace("label %", "bogus %"), call + " trailing",
                    call.replace('label %"a, b"', "label %missing")):
            self.assertEqual(next(summary.summarize(text.replace(call, bad), rules))["status"], "unsupported")

    @unittest.skipUnless(shutil.which("clang"), "requires clang")
    def test_posix_trylock_cached_replay(self):
        source = '''
        typedef struct lock pthread_mutex_t;
        extern int pthread_mutex_trylock(pthread_mutex_t *);
        extern int pthread_mutex_unlock(pthread_mutex_t *);
        extern void access_data(void);
        __attribute__((btf_decl_tag("critical")))
        int visit(pthread_mutex_t *p __attribute__((btf_decl_tag("parameter")))) {
            int rc = pthread_mutex_trylock(p);
            if (rc != 0) return rc;
            access_data();
            return pthread_mutex_unlock(p);
        }
        '''
        self.rules("zero")
        config = self.pack.read_text().replace("take", "pthread_mutex_trylock").replace(
            "drop", "pthread_mutex_unlock").replace("calls.use", "calls.access_data")
        for target in ("x86_64", "aarch64"):
            ir = subprocess.check_output(
                ["clang", "--target=" + target + "-linux-gnu", "-g", "-O2", "-S", "-emit-llvm",
                 "-x", "c", "-", "-o", "-"], input=source, text=True)
            (self.work / (target + ".ll")).write_text(ir)
        graph = self.work / "graph.jsonl"

        def replay(pack):
            self.pack.write_text(pack)
            out = StringIO()
            with redirect_stdout(out):
                rc = cache.main(["--work-dir", str(self.work), "--pack", str(self.pack),
                                 "--cache", str(self.work / "receipts.db"), "--jobs", "1",
                                 "--graph-jsonl", str(graph)])
            self.assertEqual(rc, 0)
            return json.loads(out.getvalue())

        self.assertEqual(replay(config)["checked"], 2)
        cold = graph.read_bytes()
        for row in map(json.loads, cold.splitlines()):
            self.assertEqual(row["btf_decl_tags"], ["critical"])
            self.assertEqual(row["conditional_edges"][0]["on"], "zero")
        self.assertEqual(replay(config)["hits"], 2)
        self.assertEqual(graph.read_bytes(), cold)
        self.assertEqual(replay(config.replace('"zero"', '"nonzero"'))["candidate"], 0)
        self.assertEqual(replay(config)["hits"], 2)


if __name__ == "__main__":
    unittest.main()
