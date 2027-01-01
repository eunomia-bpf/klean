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
    # Amounts computed from a parameter are resolved by constant arguments.
    "e.ll": "define void @drop(i32 %n) {\n  %a = sub i32 1, %n\n  %w = sext i32 %a to i64\n"
            + site("addq", "%w") + DEC + "  ret void\n}\n"
            + "define void @forward(i32 %n) {\n  call void @drop(i32 %n)\n  ret void\n}\n"
            + straight("take", site("addq", 512))
            + straight("paired", call("take"), "  call void @drop(i32 512)\n")
            + straight("through", call("take"), "  call void @forward(i32 512)\n")
            + straight("smaller", "  call void @drop(i32 3)\n")
            + straight("unknown", "  %n = trunc i64 %v to i32\n", "  call void @forward(i32 %n)\n")
            + "define void @wraps(i32 %n) {\n  %a = add nsw i32 %n, 1\n  %w = sext i32 %a to i64\n"
            + site("addq", "%w") + "  ret void\n}\n"
            + straight("overflows", "  call void @wraps(i32 2147483647)\n"),
    # Recursion replays one copy per constant, up to the bound.
    "f.ll": "".join(
        f"define void @{name}(i1 %c, i32 %n) {{\n  %w = sext i32 %n to i64\n"
        + site("addq", "%w") + site("subq", "%w") + f"  %m = add i32 %n, {step}\n"
        + f"  br i1 %c, label %more, label %out\nmore:\n  call void @{name}(i1 %c, i32 %m)\n"
        + "  br label %out\nout:\n  ret void\n}\n"
        for name, step in (("steady", 0), ("climbs", 1)))
            + straight("holds", "  call void @steady(i1 %c, i32 4)\n")
            + straight("runs_out", "  call void @climbs(i1 %c, i32 4)\n"),
    # LLVM instructions which write the counter or expose its address.
    "d.ll": straight("stores", "  store i64 5, ptr @__preempt_count\n")
            + straight("segment", "  store volatile i64 %v, ptr addrspace(256) @__preempt_count\n")
            + straight("rmw", "  %o = atomicrmw add ptr @__preempt_count, i64 1 seq_cst\n")
            + straight("swaps", "  %o = cmpxchg ptr @__preempt_count, i64 0, i64 1 seq_cst seq_cst\n")
            + straight("fills", "  call void @llvm.memset.p0.i64(ptr @__preempt_count, i8 0, i64 8, i1 false)\n")
            + straight("offset", "  store i8 0, ptr getelementptr (i8, ptr @__preempt_count, i64 1)\n")
            + straight("escapes", "  call void @opaque_sink(ptr @__preempt_count)\n")
            + straight("shifted", '  call void asm sideeffect "incq %gs:$0", "=*m,*m"('
                       + ", ".join(["ptr elementtype(i64) getelementptr (i8, ptr @__preempt_count, i64 8)"] * 2)
                       + ")\n")
            + straight("quoted", '  store i64 5, ptr @"__preempt_count"\n')
            + straight("escaped", '  store i64 5, ptr @"__preempt\\5Fcount"\n')
            + straight("indirectly", call("quoted"))
            # Reads and a global whose name only starts alike change nothing.
            + straight("reads", "  %a = load i64, ptr @__preempt_count\n",
                       "  %b = load volatile i64, ptr addrspace(256) @__preempt_count\n")
            + straight("other", "  store i64 0, ptr @__preempt_count.copy\n",
                       '  store i64 0, ptr @"__preempt_count copy"\n'),
}


class ResourceTest(unittest.TestCase):
    def run_tool(self, *extra):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            for name, body in UNITS.items():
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
            "twice": (0, 1, [0, 1]), "reads": (0, 0, [0]), "other": (0, 0, [0]),
            "above": (0, 0, [0]), "take": (0, 512, [512]), "paired": (0, 512, [0]),
            "through": (0, 512, [0]), "smaller": (3, 0, [-3]),
            "holds": (0, 4, [0])})
        self.assertEqual(report["stats"]["unsummarized"], {
            "unmodeled counter update": 15, "callee without summary": 5, "unbounded height": 1,
            "no fixed point": 1})

    def test_root_underflow(self):
        code, report = self.run_tool("--root", "unlock", "--propose-only")
        self.assertEqual(code, 1)
        self.assertEqual(report["stats"]["rejected_roots"], ["unlock"])


if __name__ == "__main__":
    unittest.main()
