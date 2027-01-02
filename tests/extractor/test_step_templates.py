"""Straight-line assembly templates reach the step-bound check with a binding residual."""

from hashlib import sha1, sha256
from pathlib import Path
from io import StringIO
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def parse(body):
    fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                     'target triple = "x86_64-unknown-linux-gnu"\n'
                     "define i64 @run(i64 %a) {\nentry:\n"
                     f"{body}  ret i64 %a\n}}\n")
    return fn


def template(text, flags=""):
    return parse(f'  call void asm sideeffect {flags}"{text}", "r"(i64 %a)\n')


class StepTemplates(unittest.TestCase):
    def check(self, fn, key):
        plans = {key: ssa.returning_plans(fn)[key]}
        out = StringIO()
        K.emit_lean_fn(out, fn)
        definition = out.getvalue().partition("\ndef asmSites_")[0]
        with tempfile.NamedTemporaryFile() as guard:
            ssa.check([(dict(name=fn["name"]), definition, plans)], guard)
        return plans[key]

    def test_straight_template_is_conditional(self):
        for text in ("incq %gs:$0", "lock xaddq $0, %gs:0", "cli\\0A\\09sti"):
            plan = self.check(template(text), ssa.STEP_TEMPLATES)
            self.assertEqual(plan["residual"], ["binaryBinding"])

    def test_transfers_are_not_proposed(self):
        for text in ("call foo", "rep; stosb", "1: jmp 1b", "ud2", "pause # c\\0ajmp f",
                     "pause /* # */ ; jmp f", "addl $$1, %gs:0\\0A\\09lock"):
            self.assertNotIn(ssa.STEP_TEMPLATES, ssa.returning_plans(template(text)))

    def test_blank_template_stays_unconditional(self):
        fn = template("")
        self.assertNotIn(ssa.STEP_TEMPLATES, ssa.returning_plans(fn))
        self.assertNotIn("residual", self.check(fn, "returning_step_bounds"))

    def test_comment_and_dollar_templates_are_straight(self):
        for text in ("pause # c", "incq %gs:$0 # counter", "lock; addl $$0,-4(%rsp)"):
            with self.subTest(text=text):
                self.assertIn(ssa.STEP_TEMPLATES, ssa.returning_plans(template(text)))

    def lowered_asm(self, body):
        clang = next((p for name in ("clang", "clang-19") if (p := shutil.which(name))), None)
        if clang is None:
            self.skipTest("clang not installed to lower the fixture")
        source = ('target datalayout = "e-p:64:64-i64:64"\n'
                  'target triple = "x86_64-unknown-linux-gnu"\n'
                  "define i64 @run(i64 %a) {\nentry:\n" + body + "  ret i64 %a\n}\n")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "unit.ll"
            path.write_text(source)
            result = subprocess.run([clang, "-x", "ir", "-S", "-o", "-", str(path)],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout

    def test_inteldialect_alternative_is_not_proposed(self):
        text = "pause $(# att-only $| ; ud2 $)"
        body = f'  call void asm sideeffect inteldialect "{text}", "r"(i64 %a)\n'
        lowered = self.lowered_asm(body)
        self.assertIn("pause", lowered)
        self.assertIn("ud2", lowered)
        self.assertNotIn(ssa.STEP_TEMPLATES, ssa.returning_plans(template(text, "inteldialect")))
        # The planner mirror rejects the alternative even without the dialect flag.
        self.assertNotIn(ssa.STEP_TEMPLATES, ssa.returning_plans(template(text)))
        # A plain comment in the same position keeps a straight template.
        self.assertIn(ssa.STEP_TEMPLATES, ssa.returning_plans(template("pause # att-only")))

    def replay(self, body):
        """Run production replay over one unit and return its template stream."""
        header = ('target datalayout = "e-p:64:64-i64:64"\n'
                  'target triple = "x86_64-unknown-linux-gnu"\n')
        source = header + "define i64 @run(i64 %a) {\nentry:\n" + body + \
            "  ret i64 %a\n}\n"
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work / "ir").mkdir()
            (work / "ir/unit.ll").write_text(source)
            pack = work / "pack.toml"
            pack.write_text("")
            fn, = K.iter_functions(source)
            hashes = {quote(fn["name"], safe="$") + "@unit.ll":
                      sha1(K.canon_fn(fn).encode()).hexdigest()[:16]}
            units = {"unit.ll": {}}
            report = ssa.replay(work, None, pack, work / "lock",
                                dict(function_hashes=hashes, functions_extracted=len(hashes)),
                                units)
            self.reconcile(work, report, units)
            self.published = report, units
            sample = work / "template-step-bounds.jsonl"
            rows = [json.loads(line) for line in sample.read_text().splitlines()]
            row = report["step_bounds"]["straight_templates"]
            self.assertEqual(row["receipts_sha256"],
                             sha256(sample.read_bytes()).hexdigest())
            return row, rows

    def reconcile(self, work, report, units):
        """Recompute each published row from the bytes of its own stream."""
        paths = {key: (key,) for key in ssa.PROPERTIES}
        paths.update({key: (base, "returning_calls") for key, base in ssa.RETURNING.items()})
        paths.update({key: (base, "private_slots_returning" if returning else "private_slots")
                      for key, (base, returning) in ssa.PRIVATE.items()})
        paths.update({
            "reduced_stores": ("defined_stores", "reduced_product"),
            ssa.LOOPS: ("step_bounds", "loops"),
            ssa.RETURNING_LOOPS: ("step_bounds", "returning_loops"),
            ssa.GOTOS: ("step_bounds", "asm_goto"),
            ssa.TEMPLATES: ("read_only", "read_templates"),
            ssa.STEP_TEMPLATES: ("step_bounds", "straight_templates"),
        })

        def published(node, path=()):
            if "receipts_sha256" in node:
                yield path
            for name, value in node.items():
                if isinstance(value, dict):
                    yield from published(value, (*path, name))

        # The mapping exhausts both the report rows and the stream files.
        self.assertEqual(sorted(published(report)), sorted(paths.values()))
        files = {key: work / (key.replace("_", "-") + ".jsonl") for key in paths}
        self.assertEqual(sorted(work.glob("*.jsonl")), sorted(files.values()))
        for key, path in paths.items():
            row = report
            for name in path:
                row = row[name]
            raw = files[key].read_bytes()
            rows = [json.loads(line) for line in raw.decode().splitlines()]
            closed = sum(not r["residual"] for r in rows)
            self.assertEqual(row["receipts_sha256"], sha256(raw).hexdigest(), key)
            tiers = row["tiers"]
            # The reduced-product row counts its closed receipts at every tier.
            checked = closed if key == "reduced_stores" else len(rows)
            self.assertEqual((tiers["LocallyCertified"], tiers["ConditionallyMachineVerified"],
                              tiers["ClosedForProperty"]), (checked, checked, closed), key)
            scope = units["unit.ll"].get(key, {})
            self.assertEqual((scope.get("checked", 0), scope.get("closed", 0)),
                             (len(rows), closed), key)

    def test_replay_counts_a_closed_row(self):
        # No call or assembly: the step bound carries no residual.
        self.replay("")
        report, units = self.published
        self.assertEqual(report["step_bounds"]["tiers"]["ClosedForProperty"], 1)
        self.assertEqual(units["unit.ll"]["step_bounds"]["closed"], 1)

    def test_replay_reports_empty_and_populated_template_streams(self):
        row, rows = self.replay("")
        self.assertEqual(rows, [])
        self.assertEqual(row["tiers"]["LocallyCertified"], 0)
        row, rows = self.replay('  call void asm sideeffect "incq %gs:$0", "r"(i64 %a)\n')
        self.assertEqual(row["tiers"], dict(Extracted=1, LocallyCertified=1,
                                            ConditionallyMachineVerified=1,
                                            ClosedForProperty=0))
        self.assertEqual([(r["name"], r["residual"]) for r in rows],
                         [("run", ["binaryBinding"])])


if __name__ == "__main__":
    unittest.main()
