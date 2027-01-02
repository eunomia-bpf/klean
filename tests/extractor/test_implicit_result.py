"""A value written without `%N =` takes LLVM's next local number."""

from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor/llvm"))
import extract as K


def emit(insert, result):
    fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                     "define i64 @run() {\n"
                     "  %p = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 7, i64 11)\n"
                     f"  {insert}\n"
                     f"  %r = extractvalue {{ i64, i1 }} {result}, 0\n"
                     "  ret i64 %r\n}\n")
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def replay(definition, value):
    """Check the returned word of the emitted function in the Lean kernel."""
    name = definition.partition("def ")[2].split()[0]
    source = ("import Solver.Llvm.Effect\nopen Klean.Llvm\n" + definition +
              f"\nexample : (runFn {name} 2 {{ mem := {{ next := 1, blocks := [] }} }}).map "
              f"Scalar.concrete = some (some {value}) := by decide\n")
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "Replay.lean"
        path.write_text(source)
        return subprocess.run(["lake", "env", "lean", "-j1", str(path)], cwd=ROOT,
                              capture_output=True, text=True)


class ImplicitResult(unittest.TestCase):
    INSERT = "insertvalue { i64, i1 } %p, i64 42, 0"

    def check(self, insert, result, value):
        definition = emit(insert, result)
        done = replay(definition, value)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        # The other word must be refused, so the replay cannot pass vacuously.
        self.assertNotEqual(replay(definition, 60 - value).returncode, 0)

    def test_source_pair_is_unchanged(self):
        self.check(self.INSERT, "%p", 18)

    def test_implicit_result_holds_the_update(self):
        # `%0` is the unnamed entry block, so the insert is `%1`.
        self.check(self.INSERT, "%1", 42)

    def test_named_result_control(self):
        self.check("%u = " + self.INSERT, "%u", 42)
        self.check("%u = " + self.INSERT, "%p", 18)

    def test_numbering_follows_a_labelled_block(self):
        fn, = K.parse_ll("define i64 @run(i64 %x) {\nentry:\n"
                         "  add i64 %x, 1\n  add i64 %0, 1\n  ret i64 %1\n}\n")
        self.assertEqual([ins["result"] for ins in fn["blocks"][0][1]][:2], ["%0", "%1"])

    def test_void_instructions_take_no_number(self):
        fn, = K.parse_ll("define i64 @run(ptr %p) {\nentry:\n"
                         "  store i64 1, ptr %p\n  call void @f()\n"
                         "  load i64, ptr %p\n  ret i64 %0\n}\n")
        self.assertEqual([ins["result"] for ins in fn["blocks"][0][1]],
                         [None, None, "%0", None])

    def test_discarded_call_keeps_no_result(self):
        fn, = K.parse_ll("define i64 @run() {\nentry:\n"
                         "  call i64 @f()\n  add i64 1, 1\n  ret i64 %1\n}\n")
        self.assertEqual([ins["result"] for ins in fn["blocks"][0][1]][:2], [None, "%1"])


if __name__ == "__main__":
    unittest.main()
