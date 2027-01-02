"""Call trees bound by the whole-build sweep, checked by the Lean kernel."""
import json
import subprocess
import sys
import tempfile
import unittest
from hashlib import sha1
from io import StringIO
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "usecases/linux/scripts"))
import callees

HEADER = """
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
"""

CALLER = HEADER + """
declare void @leaf()
declare void @store(ptr)
declare void @replaceable()
declare void @outside()

define void @chain() {
entry:
  call void @middle()
  ret void
}

define internal void @middle() {
entry:
  call void @leaf()
  ret void
}

define void @again() {
entry:
  call void @again()
  ret void
}

define void @writes(ptr %p) {
entry:
  call void @store(ptr %p)
  ret void
}

define void @weak_target() {
entry:
  call void @replaceable()
  ret void
}

define void @unbound() {
entry:
  call void @outside()
  ret void
}
"""

QUIET = HEADER + """
define void @barrier() {
entry:
  call void asm sideeffect "", "~{memory}"()
  ret void
}

define void @through() {
entry:
  call void @barrier()
  %x = call i64 asm "movq %gs:$1, $0", "=r,*m"(ptr elementtype(i64) null)
  ret void
}

define void @opaque() {
entry:
  call void asm sideeffect "incl $0", "*m"(ptr elementtype(i32) null)
  ret void
}

define void @over_opaque() {
entry:
  call void @barrier()
  call void @opaque()
  ret void
}
"""

CALLEE = HEADER + """
define void @leaf() {
entry:
  ret void
}

define void @store(ptr %p) {
entry:
  store i32 0, ptr %p
  ret void
}

define weak void @replaceable() {
entry:
  ret void
}
"""


def build(root, linked):
    """Two units. Only the members of vmlinux.a can bind across units."""
    entries, inventory = [], {}
    (root / "ir").mkdir()
    for name, source in (("a", CALLER), ("b", CALLEE)):
        unit = str(root / f"{name}.c")
        entry = dict(directory=str(root), file=unit, command=f"cc -c -o {name}.o {name}.c")
        entries.append(entry)
        (root / f"{name}.o").write_bytes(b"")
        Path(callees.extract.ll_path(root / "ir", entry)).write_text(source)
        for fn in callees.extract.iter_functions(source):
            digest = sha1(callees.extract.canon_fn(fn).encode()).hexdigest()[:16]
            inventory[quote(fn["name"], safe="$") + "@" + unit] = digest
    (root / "compile_commands.json").write_text(json.dumps(entries))
    if linked:
        subprocess.run(["ar", "rcST", "vmlinux.a", *linked], cwd=root, check=True)
    return dict(function_hashes=inventory, functions_extracted=len(inventory))


class Callees(unittest.TestCase):
    def run_replay(self, linked):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            inventory = build(root, linked)
            report = callees.replay(root, root, ROOT / "tests/extractor/preempt.toml",
                                    root / "lock", inventory)
            rows = (root / "read-only-callees.jsonl").read_text().splitlines()
            return report, {row["name"]: len(row["callees"]) for row in map(json.loads, rows)}

    def test_closed_trees(self):
        report, rows = self.run_replay(["a.o", "b.o"])
        self.assertEqual(rows, {"again": 0, "chain": 2, "middle": 1})
        self.assertEqual(report["tiers"]["ClosedForProperty"], 3)

    def test_quiet_templates_keep_their_premise(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ir").mkdir()
            unit = str(root / "q.c")
            entry = dict(directory=str(root), file=unit, command="cc -c -o q.o q.c")
            (root / "compile_commands.json").write_text(json.dumps([entry]))
            Path(callees.extract.ll_path(root / "ir", entry)).write_text(QUIET)
            hashes = {quote(fn["name"], safe="$") + "@" + unit:
                      sha1(callees.extract.canon_fn(fn).encode()).hexdigest()[:16]
                      for fn in callees.extract.iter_functions(QUIET)}
            report = callees.replay(root, root, ROOT / "tests/extractor/preempt.toml",
                                    root / "lock",
                                    dict(function_hashes=hashes, functions_extracted=len(hashes)))
            self.assertEqual((root / "read-only-callees.jsonl").read_text(), "")
            rows = [json.loads(line) for line in
                    (root / "read-only-callees-templates.jsonl").read_text().splitlines()]
            self.assertEqual({row["name"]: row["residual"] for row in rows},
                             {"through": ["binaryBinding"]})
            self.assertEqual(report["templates"]["tiers"]["ConditionallyMachineVerified"], 1)
            self.assertEqual(report["templates"]["tiers"]["ClosedForProperty"], 0)

    def test_unlinked_units_do_not_bind(self):
        _, rows = self.run_replay(None)
        self.assertEqual(rows, {"again": 0})
        _, rows = self.run_replay(["a.o"])
        self.assertEqual(rows, {"again": 0})

    def test_kernel_rejects_a_storing_callee(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            inventory = build(root, ["a.o", "b.o"])
            functions = callees.collect(root, root, ROOT / "tests/extractor/preempt.toml",
                                        inventory["function_hashes"])
            a, b = str(root / "a.c"), str(root / "b.c")
            keys = {(a, "writes"), (b, "store")}
            # The search emits no definition for a storing body. Supply it.
            store = next(fn for fn in callees.extract.iter_functions(CALLEE)
                         if fn["name"] == "store")
            out = StringIO()
            callees.extract.emit_lean_fn(out, store)
            functions[b, "store"].update(definition=out.getvalue().partition("\ndef asmSites_")[0],
                                         symbol=callees.extract.lean_symbol("store"))
            forged = {(a, "writes"): {"store": (b, "store")}, (b, "store"): {}}
            with (root / "lock").open("a") as guard:
                with self.assertRaises(subprocess.CalledProcessError):
                    callees.check(callees.render(0, keys, functions, forged), 1, guard)


class Bounds(unittest.TestCase):
    def run_replay(self, linked):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            inventory = build(root, linked)
            report = callees.replay_bounds(root, root, ROOT / "tests/extractor/preempt.toml",
                                           root / "lock", inventory)
            rows = (root / "step-bounds-callees.jsonl").read_text().splitlines()
            return report, {row["name"]: row["limit"] for row in map(json.loads, rows)}

    def test_trees_without_cycles(self):
        # Stores are allowed. Recursion, unbound and weak callees get no bound.
        report, rows = self.run_replay(["a.o", "b.o"])
        self.assertEqual(rows, {"chain": 7, "middle": 4, "writes": 5})
        self.assertEqual(report["tiers"]["ClosedForProperty"], 3)

    def test_unlinked_units_do_not_bind(self):
        self.assertEqual(self.run_replay(None)[1], {})

    def test_smaller_budget_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            inventory = build(root, ["a.o", "b.o"])
            functions = callees.collect(root, root, ROOT / "tests/extractor/preempt.toml",
                                        inventory["function_hashes"], callees.step_calls)
            targets = callees.closure(functions, callees.linked_units(root))
            plans, height = callees.budgets(functions, targets)
            chain = next(key for key in targets if key[1] == "chain")
            plans[chain] = plans[chain][0], plans[chain][1] - 1
            code = callees.render_bounds(0, callees.reachable(chain, targets), functions,
                                         targets, plans, height)
            with self.assertRaises(subprocess.CalledProcessError):
                callees.check(code, 1, (root / "lock").open("a"), "Budget")


if __name__ == "__main__":
    unittest.main()
