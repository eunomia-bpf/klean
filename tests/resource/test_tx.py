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


FLAG = -9223372036854775808
READ = 'call i64 asm "movq %gs:$1, $0", "=r,*m"(ptr elementtype(i64) @__preempt_count)'


def write_back(name, source="%saved", mask=9223372036854775807, before="", after="",
               done="%ok, label %out, label %retry"):
    """Read, call a function which keeps a unit, and write the read value back."""
    ptr = "ptr elementtype(i64) @__preempt_count"
    return define(name, f"""  %saved = {READ}
{before}  call void @lock(i1 true, i64 0)
  %first = {READ}
  %wide = shl i64 {source}, 32
  %low = ashr exact i64 %wide, 32
  %value = and i64 %low, {mask}
  br label %retry
retry:
  %old = phi i64 [ %first, %0 ], [ %seen, %retry ]
  %flags = and i64 %old, {FLAG}
  %new = or disjoint i64 %flags, %value
  %pair = call {{ i8, i64 }} asm "cmpxchgq $3, %gs:$2", "={{@ccz}},={{ax}},=*m,r,1,*m,~{{memory}}"({ptr}, i64 %new, i64 %old, {ptr})
  %seen = extractvalue {{ i8, i64 }} %pair, 1
  %zf = extractvalue {{ i8, i64 }} %pair, 0
  %ok = trunc nuw i8 %zf to i1
  call void @llvm.assume(i1 %ok)
{after}  br i1 {done}
out:
  ret void
""")


def reset(name, new, done="%ok, label %out, label %retry", before=""):
    """Replace the counter bits of whatever value the exchange finds."""
    ptr = "ptr elementtype(i64) @__preempt_count"
    return define(name, f"""{before}  %first = {READ}
  br label %retry
retry:
  %old = phi i64 [ %first, %0 ], [ %seen, %retry ]
  %flags = and i64 %old, {FLAG}
  %other = or disjoint i64 %flags, 2
  %pair = call {{ i8, i64 }} asm "cmpxchgq $3, %gs:$2", "={{@ccz}},={{ax}},=*m,r,1,*m,~{{memory}}"({ptr}, i64 {new}, i64 %old, {ptr})
  %seen = extractvalue {{ i8, i64 }} %pair, 1
  %zf = extractvalue {{ i8, i64 }} %pair, 0
  %ok = trunc nuw i8 %zf to i1
  br i1 {done}
out:
  ret void
""")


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
    # Only a value read earlier in the same invocation restores the counter.
    "e.ll": write_back("restores") + straight("restoring", call("restores"), call("unlock"))
            + write_back("argument", source="%v")
            + write_back("elsewhere", source="%g",
                         before="  %g = load i64, ptr @stash\n")
            + write_back("keeps_flags", mask=-1)
            # Leaving on failure keeps the unit, so both net changes remain.
            + write_back("on_failure", done="%ok, label %retry, label %out")
            + write_back("later", after="  call void @lock(i1 true, i64 0)\n")
            + write_back("unchecked", done="%c, label %out, label %retry"),
    # An exchange may write a constant next to the flag bits.
    "f.ll": reset("to_two", "%other") + reset("to_zero", "%flags")
            + straight("after_reset", call("to_two"), DEC)
            + straight("too_far", call("to_zero"), DEC)
            + reset("kept", "%other", before=INC)
            + reset("unknown", "%v")
            # The failure edge writes nothing.
            + reset("one_try", "%other", done="%ok, label %out, label %quit\nquit:\n  ret void\n"
                    "dead:\n  br i1 %c, label %out, label %retry"),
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
        code, report = self.run_tool("--root", "nested", "--flag-mask", "0x8000000000000000")
        self.assertEqual(code, 0)
        self.assertTrue(report["stats"]["replayed"])
        found = {f["name"]: (f["req"], f["peak"], f["deltas"]) for f in report["functions"]
                 if f["unit"] != "f.ll"}
        fixed = {f["name"]: (f["req"], f["peak"], f["deltas"], f["consts"])
                 for f in report["functions"] if f["unit"] == "f.ll"}
        self.assertEqual(fixed, {
            "to_two": (0, 2, [], [2]), "to_zero": (0, 0, [], [0]),
            "after_reset": (0, 2, [], [1]), "kept": (0, 2, [], [2]),
            "one_try": (0, 2, [0], [2])})
        # Both linked candidates keep their own summary.
        self.assertEqual(sorted(f["peak"] for f in report["functions"] if f["name"] == "either"), [0, 1])
        del found["either"]
        self.assertEqual(found, {
            "unlock": (1, 0, [-1]), "lock": (0, 1, [1]), "nested": (0, 2, [0]),
            "weighted": (0, 512, [0]), "again": (0, 1, [0]),
            "twice": (0, 1, [0, 1]), "reads": (0, 0, [0]), "other": (0, 0, [0]),
            # The unit kept by `lock` is gone again.
            "restores": (0, 1, [0]), "restoring": (1, 1, [-1]), "on_failure": (0, 1, [0, 1])})
        self.assertEqual(report["stats"]["unsummarized"], {
            "unmodeled counter update": 17, "callee without summary": 2, "unbounded height": 1,
            "no fixed point": 1, "release below a constant": 1})

    def test_root_underflow(self):
        code, report = self.run_tool("--root", "unlock", "--propose-only")
        self.assertEqual(code, 1)
        self.assertEqual(report["stats"]["rejected_roots"], ["unlock"])


if __name__ == "__main__":
    unittest.main()
