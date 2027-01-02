#!/usr/bin/env python3
"""Counter summaries from LLVM IR through the Lean replay."""
import json
from pathlib import Path
import re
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
            + define("via_indirect", "  %f = load ptr, ptr @fn\n  call void %f(i1 true, i64 0)\n  ret void\n")
            + straight("via_undefined", call("missing_callee"))
            + straight("via_asm", '  call void asm sideeffect "nop", ""()\n')
            # Templates which spell the symbol need no operand to write it.
            + straight("named", '  call void asm sideeffect "incq %gs:__preempt_count(%rip)", ""()\n')
            + straight("immediate", '  call void asm sideeffect "movq $$__preempt_count, %rax", "~{rax}"()\n')
            + straight("spelled", '  call void asm sideeffect "incq __preempt\\5Fcount+4(%rip)", ""()\n')
            + straight("namesake", '  call void asm sideeffect "incq __preempt_count.copy(%rip)", ""()\n')
            # Reads and a global whose name only starts alike change nothing.
            + straight("reads", "  %a = load i64, ptr @__preempt_count\n",
                       "  %b = load volatile i64, ptr addrspace(256) @__preempt_count\n")
            + straight("other", "  store i64 0, ptr @__preempt_count.copy\n",
                       '  store i64 0, ptr @"__preempt_count copy"\n'),
}


ALIAS_UNITS = {
    # A public alias, an alias chain, and a local alias to a local definition.
    "e.ll": straight("lock", INC) + straight("unlock", DEC)
            + "@lock_alias = alias void (i1, i64), ptr @lock\n"
            + "@lock_alias2 = alias void (i1, i64), ptr @lock_alias\n"
            + "define internal void @held(i1 %c, i64 %v) {\n" + INC + "  ret void\n}\n"
            + "@held_alias = internal alias void (i1, i64), ptr @held\n"
            + "define internal void @priv(i1 %c, i64 %v) {\n" + INC + "  ret void\n}\n"
            + "@shared = internal alias void (i1, i64), ptr @priv\n"
            + "@loop1 = alias void (i1, i64), ptr @loop2\n"
            + "@loop2 = alias void (i1, i64), ptr @loop1\n"
            + "@dangling = alias void (i1, i64), ptr @missing\n"
            + "@data_alias = alias i64, ptr @__preempt_count\n"
            + straight("via_public_alias", call("lock_alias"))
            + straight("via_chain", call("lock_alias2"))
            + straight("via_internal_alias", call("held_alias"))
            + straight("via_local_shared", call("shared"))
            + straight("via_loop", call("loop1"))
            + straight("via_dangling", call("dangling"))
            + straight("via_data", call("data_alias")),
    # The public definition of a name a local alias in another unit shadows,
    # and a weak alias of the same name as a public definition.
    "f.ll": straight("shared", DEC)
            + straight("mixed", DEC)
            + "@mixed = weak alias void (i1, i64), ptr @lock\n"
            + straight("via_public_shared", call("shared"))
            + straight("via_mixed", call("mixed")),
    # A public alias to a name with several public definitions.
    "g.ll": "@either_alias = alias void (i1, i64), ptr @either\n"
            + straight("via_either_alias", call("either_alias")),
    "h.ll": straight("either", INC),
    "i.ll": straight("either"),
}


def trylock(name, ty, fail, ok):
    """Acquire only on the arm which returns nonzero."""
    return (f"define {ty} @{name}(i1 %c) {{\n  br i1 %c, label %take, label %out\ntake:\n" + INC
            + f"  br label %out\nout:\n  %r = phi {ty} [ {ok}, %take ], [ {fail}, %0 ]\n"
            + f"  ret {ty} %r\n}}\n")


def guarded(name, callee, ty, test="", cond="%r", arms=("drop", "out")):
    return define(name, f"  %r = call {ty} @{callee}(i1 %c)\n{test}"
                  + f"  br i1 {cond}, label %{arms[0]}, label %{arms[1]}\ndrop:\n" + DEC
                  + "  br label %out\nout:\n  ret void\n")


PAIRED_UNITS = {
    "p.ll": trylock("try", "i1", "false", "true") + trylock("count", "i32", "0", "1")
            + trylock("maybe", "i1", "undef", "true")
            + guarded("user", "try", "i1")
            + guarded("compared", "count", "i32", "  %t = icmp eq i32 %r, 0\n", "%t", ("out", "drop"))
            + guarded("widened", "try", "i1",
                      "  %z = zext i1 %r to i32\n  %t = icmp ne i32 %z, 0\n", "%t")
            # A wrapper passes the callee's class on.
            + "define i32 @wrap(i1 %c) {\n  %r = call i32 @count(i1 %c)\n  ret i32 %r\n}\n"
            + guarded("through", "wrap", "i32", "  %t = icmp ne i32 %r, 0\n", "%t")
            + guarded("negated", "try", "i1", "  %t = xor i1 %r, true\n", "%t", ("out", "drop"))
            + guarded("frozen", "try", "i1", "  %t = freeze i1 %r\n", "%t")
            + guarded("unknown_user", "maybe", "i1")
            + guarded("swapped", "try", "i1", arms=("out", "drop"))
            # One flag guards both the acquisition and the release.
            + define("repeated", "  br i1 %c, label %take, label %mid\ntake:\n" + INC
                     + "  br label %mid\nmid:\n  br i1 %c, label %drop, label %out\ndrop:\n"
                     + DEC + "  br label %out\nout:\n  ret void\n"),
}


class ResourceTest(unittest.TestCase):
    def run_tool(self, *extra, units=None):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            for name, body in (UNITS if units is None else units).items():
                (tmp / name).write_text(HEAD + body)
            done = subprocess.run(
                [sys.executable, ROOT / "solver/flow/resource_tx.py", "--work-dir", tmp,
                 "--pack", PACK, "--out-dir", tmp / "out", "--json", tmp / "r.json", *extra],
                cwd=ROOT, text=True, capture_output=True)
            self.assertTrue((tmp / "r.json").exists(), done.stderr + done.stdout)
            self.source = (tmp / "out/ResourceReplay.lean").read_text()
            returns = tmp / "out/ResourceReturns.lean"
            self.returns_source = returns.read_text() if returns.exists() else ""
            return done.returncode, json.loads((tmp / "r.json").read_text())

    def listed_handlers(self):
        return {int(k) for group in re.findall(r"def handlers\d+ : List Nat := \[(.*)\]", self.source)
                for k in group.split(",") if k}

    def check_source(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "ResourceReplay.lean"
            path.write_text(source)
            return subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", path],
                                  cwd=ROOT, text=True, capture_output=True)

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
            "via_indirect": (0, 0, [0]), "via_undefined": (0, 0, [0]),
            "via_asm": (0, 0, [0]), "namesake": (0, 0, [0])})
        self.assertEqual(report["stats"]["unsummarized"], {
            "unmodeled counter update": 14, "callee without summary": 2, "unbounded height": 1,
            "no fixed point": 1})
        # Per-kind premises: via_indirect/via_undefined/via_asm and their caller.
        by_name = {f["name"]: f for f in report["functions"]}
        self.assertEqual(by_name["via_indirect"]["assumptions"], ["indirect"])
        self.assertEqual(by_name["via_undefined"]["assumptions"], ["undefined"])
        self.assertEqual(by_name["via_asm"]["assumptions"], ["assembly"])
        # `twice` resolves to a linked choice between the two `either`s, not an assumption.
        self.assertEqual(by_name["twice"]["assumptions"], [])
        self.assertEqual(by_name["namesake"]["assumptions"], ["assembly"])
        self.assertEqual(report["stats"]["assumed_callees_by_kind"],
                         {"assembly": 2, "indirect": 1, "undefined": 1})
        # The via_* and namesake functions carry no counter action, so none is active.
        self.assertEqual(report["stats"]["active_assumed_callees_by_kind"], {})
        self.assertEqual(report["stats"]["largest_assumed_premise"], ["assembly", 2])
        # The replay lists exactly the keys that require nothing and net zero.
        listed = self.listed_handlers()
        keys = {f["key"]: f["name"] for f in report["functions"]}
        self.assertEqual({keys[k] for k in listed if k in keys},
                         {"nested", "weighted", "again", "reads", "other", "namesake",
                          "via_indirect", "via_undefined", "via_asm", "either"})
        # Lean rejects a list which names a function with a net change.
        lock = next(k for k, name in keys.items() if name == "lock")
        forged = re.sub(r"(def handlers0 : List Nat := \[)", rf"\g<1>{lock}, ", self.source)
        self.assertNotEqual(forged, self.source)
        done = self.check_source(forged)
        self.assertNotEqual(done.returncode, 0, done.stdout)
        self.assertIn("decide", done.stdout)
        print(f"nested handlers: {len(listed)} of {self.source.count('⟨⟨')} table entries")

    def test_aliases(self):
        code, report = self.run_tool("--propose-only", units=ALIAS_UNITS)
        self.assertEqual(code, 0)
        found = {f["name"]: (f["req"], f["peak"], f["deltas"], f["assumed_callees"])
                 for f in report["functions"]}
        # A public alias, an alias chain and local aliases carry the aliasee.
        self.assertEqual(found["via_public_alias"], (0, 1, [1], False))
        self.assertEqual(found["via_chain"], (0, 1, [1], False))
        self.assertEqual(found["via_internal_alias"], (0, 1, [1], False))
        self.assertEqual(found["via_local_shared"], (0, 1, [1], False))
        # A local alias in one unit does not bind a public definition elsewhere.
        self.assertEqual(found["via_public_shared"], (1, 0, [-1], False))
        # Weak alias plus public definition of one name allows each candidate.
        self.assertEqual(found["via_mixed"], (1, 1, [-1, 1], False))
        # A public alias to a name with several definitions allows each.
        self.assertEqual(found["via_either_alias"], (0, 1, [0, 1], False))
        # Cycles, dangling and non-function aliases stay assumed.
        for name in ("via_loop", "via_dangling", "via_data"):
            self.assertEqual(found[name], (0, 0, [0], True), name)
        self.assertEqual(report["stats"]["unsummarized"], {})

    def test_returned_class(self):
        code, report = self.run_tool(units=PAIRED_UNITS)
        self.assertEqual(code, 0)
        found = {p["name"]: (p["req"], p["peak"], p["outs"]) for p in report["paired"]}
        # The change is balanced only because the result selects the arm.
        for name in ("user", "compared", "widened", "through", "negated", "repeated"):
            self.assertEqual(found.pop(name, None), (0, 1, [[0, None]]), name)
        # Releasing on the wrong arm stays unbalanced, and an `undef` failure
        # value keeps both arms on that path. `freeze` removes nothing.
        self.assertEqual(found, {"swapped": (1, 1, [[-1, None], [1, None]]),
                                 "unknown_user": (1, 1, [[-1, None], [0, None]])})
        plain = {f["name"]: f["deltas"] for f in report["functions"]}
        self.assertEqual(plain["frozen"], [-1, 0, 1])
        # The function list and the counts use the paired summaries.
        self.assertEqual(plain["user"], [0])
        self.assertTrue({f["name"]: f["paired"] for f in report["functions"]}["user"])
        stats = report["stats"]
        self.assertEqual(stats["nonzero_net"],
                         sum(f["deltas"] not in ([], [0]) for f in report["functions"]))
        self.assertLess(stats["nonzero_net"], stats["nonzero_net_before_pairing"])
        # Lean admits the balanced paired functions as handlers and no other.
        listed = re.findall(r"def handlers0 : List Nat := \[(.*)\]", self.returns_source)[0]
        self.assertTrue(listed)
        outside = re.sub(r"(def handlers0 : List Nat := \[)", r"\g<1>999, ", self.returns_source)
        done = self.check_source(outside)
        self.assertNotEqual(done.returncode, 0, done.stdout)
        self.assertEqual(report["stats"]["paired_tightened"], 8)
        source = self.returns_source
        forged = source.replace("⟨1, some true⟩", "⟨1, some false⟩", 1)
        self.assertNotEqual(forged, source)
        done = self.check_source(forged)
        self.assertNotEqual(done.returncode, 0, done.stdout)

    def test_returned_class_in_parts(self):
        # More paired functions than one checked part holds.
        users = "".join(guarded(f"user{n}", "try", "i1") for n in range(40))
        code, report = self.run_tool(units={"p.ll": trylock("try", "i1", "false", "true") + users})
        self.assertEqual(code, 0)
        self.assertEqual(report["stats"]["paired_tightened"], 40)
        self.assertIn("def handlers32", self.returns_source)

    def test_root_underflow(self):
        code, report = self.run_tool("--root", "unlock", "--propose-only")
        self.assertEqual(code, 1)
        self.assertEqual(report["stats"]["rejected_roots"], ["unlock"])


if __name__ == "__main__":
    unittest.main()
