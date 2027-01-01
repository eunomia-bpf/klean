#!/usr/bin/env python3
"""Counter summaries from LLVM IR through the Lean replay."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PACK = ROOT / "tests/resource/preempt.toml"
HEAD = 'target triple = "x86_64-unknown-linux-gnu"\n@__preempt_count = external global i64\n'


def site(text, value=None):
    ptr = "ptr elementtype(i64) @__preempt_count"
    if value is None:
        return f'  call void asm sideeffect "{text} %gs:$0", "=*m,*m"({ptr}, {ptr})\n'
    return f'  call void asm sideeffect "{text} $1, %gs:$0", "=*m,re,*m"({ptr}, i64 {value}, {ptr})\n'


def define(name, body):
    return f"define void @{name}(i1 %c, i64 %v) {{\n{body}}}\n"


INC, DEC = site("incq"), site("decq")


def call(name):
    return f"  call void @{name}(i1 true, i64 0)\n"


def straight(name, *body):
    return define(name, "".join(body) + "  ret void\n")


UNITS = {
    "a.ll": straight("unlock", DEC) + straight("lock", INC)
            + straight("nested", call("lock"), call("lock"), call("unlock"), call("unlock"))
            + straight("weighted", site("addq", 512), site("addq", -511), DEC)
            + straight("opaque", site("addq", "%v"))
            + straight("above", call("opaque"))
            + define("again", "  br i1 %c, label %more, label %out\nmore:\n" + INC
                     + DEC + call("again") + "  br label %out\nout:\n  ret void\n")
            # Holding across recursion has no finite peak.
            + define("deeper", "  br i1 %c, label %more, label %out\nmore:\n" + INC
                     + call("deeper") + DEC + "  br label %out\nout:\n  ret void\n")
            + define("grows", "  br label %loop\nloop:\n" + INC
                     + "  br i1 %c, label %loop, label %out\nout:\n  ret void\n")
            + straight("twice", call("either")),
    "b.ll": straight("either", INC),
    "c.ll": straight("either"),
}


def trylock(success, failure):
    """Returns 1 holding the counter and 0 without it, through a phi."""
    return ("define i32 @trylock(i1 %c) {\n  br i1 %c, label %take, label %out\ntake:\n" + INC
            + f"  br label %out\nout:\n  %r = phi i32 [ {success}, %take ], [ {failure}, %0 ]\n"
            "  ret i32 %r\n}\n")


def guarded(name, then, other, callee="trylock"):
    return define(name, f"  %r = call i32 @{callee}(i1 %c)\n  %z = icmp eq i32 %r, 0\n"
                  "  br i1 %z, label %no, label %yes\nyes:\n" + then
                  + "  br label %out\nno:\n" + other + "  br label %out\nout:\n  ret void\n")


# The previous lock is released only after the next try, as a hand-over-hand walk does.
HANDOVER = (
    "define void @handover(i1 %c) {\n  br label %loop\nloop:\n"
    "  %held = phi i1 [ false, %0 ], [ true, %next ]\n"
    "  %r = call i32 @trylock(i1 %c)\n  %failed = icmp eq i32 %r, 0\n"
    "  br i1 %held, label %drop, label %test\ndrop:\n" + DEC + "  br label %test\n"
    "test:\n  br i1 %failed, label %out, label %next\n"
    "next:\n  br i1 %c, label %loop, label %last\n"
    "last:\n" + DEC + "  br label %out\nout:\n  ret void\n}\n")


class ResourceTest(unittest.TestCase):
    def run_tool(self, *extra, units=UNITS):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            for name, body in units.items():
                (tmp / name).write_text(HEAD + body)
            done = subprocess.run(
                [sys.executable, ROOT / "solver/flow/resource_tx.py", "--work-dir", tmp,
                 "--pack", PACK, "--out-dir", tmp / "out", "--json", tmp / "r.json", *extra],
                cwd=ROOT, text=True, capture_output=True)
            self.assertTrue((tmp / "r.json").exists(), done.stderr + done.stdout)
            return done.returncode, json.loads((tmp / "r.json").read_text())

    def test_replay(self):
        code, report = self.run_tool("--root", "nested")
        self.assertEqual(code, 0)
        self.assertTrue(report["stats"]["replayed"])
        found = {f["name"]: (f["req"], f["peak"], f["deltas"]) for f in report["functions"]}
        # Both linked candidates keep their own summary.
        self.assertEqual(sorted(f["peak"] for f in report["functions"] if f["name"] == "either"), [0, 1])
        del found["either"]
        self.assertEqual(found, {
            "unlock": (1, 0, [-1]), "lock": (0, 1, [1]), "nested": (0, 2, [0]),
            "weighted": (0, 512, [0]), "again": (0, 1, [0]),
            "twice": (0, 1, [0, 1])})
        self.assertEqual(report["stats"]["unsummarized"], {
            "unmodeled counter update": 1, "callee without summary": 1, "unbounded height": 1,
            "no fixed point": 1})

    def test_results_select_the_net_change(self):
        unit = (trylock(1, 0) + guarded("balanced", DEC, "")
                + define("forward", "  %r = call i32 @trylock(i1 %c)\n  ret void\n")
                .replace("define void", "define i32").replace("ret void", "ret i32 %r")
                + guarded("wrapped", DEC, "", "forward") + HANDOVER
                + guarded("inverted", "", DEC))
        code, report = self.run_tool("--root", "balanced", "--root", "wrapped",
                                     "--root", "handover", units={"t.ll": unit})
        self.assertEqual(code, 0)
        self.assertTrue(report["stats"]["replayed"])
        found = {f["name"]: (f["req"], f["peak"], f["deltas"]) for f in report["functions"]}
        self.assertEqual(found, {
            "trylock": (0, 1, [0, 1]), "forward": (0, 1, [0, 1]), "balanced": (0, 1, [0]),
            "wrapped": (0, 1, [0]), "handover": (0, 2, [0]),
            # Releasing on the failure path still needs the caller to hold one.
            "inverted": (1, 1, [-1, 1])})

    def test_unrelated_result_is_not_split(self):
        # Both results occur with and without the counter, so nothing is learned.
        unit = (trylock(1, 1) + guarded("unknown", DEC, ""))
        code, report = self.run_tool("--propose-only", units={"t.ll": unit})
        self.assertEqual(code, 0)
        found = {f["name"]: (f["req"], f["deltas"]) for f in report["functions"]}
        self.assertEqual(found["unknown"], (1, [-1, 0]))

    def test_root_underflow(self):
        code, report = self.run_tool("--root", "unlock", "--propose-only")
        self.assertEqual(code, 1)
        self.assertEqual(report["stats"]["rejected_roots"], ["unlock"])


if __name__ == "__main__":
    unittest.main()
