"""Replay physical peer writes and reject individual changes to the proofs."""
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
SOURCE = Path(__file__).with_name("PeerInterference.lean").read_text()


class PeerInterference(unittest.TestCase):
    def check(self, source):
        result = subprocess.run(
            ["lake", "env", "lean", "-j1", "-M8192", "-DwarningAsError=true", "--json", "--stdin"],
            input=source, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            env=dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1"))
        self.assertNotIn("excessive memory consumption", result.stdout.lower())
        return result

    def test_positive(self):
        result = self.check(SOURCE)
        self.assertEqual(result.returncode, 0, result.stdout)
        reports = [json.loads(line)["data"] for line in result.stdout.splitlines()]
        self.assertEqual(len(reports), 6)
        for message in reports:
            self.assertRegex(message, r"depends on axioms: \[propext(, Classical.choice, Quot.sound)?\]$")

    def reject(self, before, after, expected):
        self.assertEqual(SOURCE.count(before), 1)
        result = self.check(SOURCE.replace(before, after))
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertEqual(result.returncode, 1, result.stdout)
        errors = [item["data"] for item in map(json.loads, result.stdout.splitlines())
                  if item["severity"] == "error"]
        self.assertTrue(errors, result.stdout)
        for message in errors:
            self.assertRegex(message, r"(?s)^(Application type mismatch:|"
                             r"Tactic .decide. proved that the proposition.*is false$)")
        self.assertIn(expected, errors[0])

    def test_counter(self):
        self.reject("write s.memory 0 16", "write s.memory 0 17", "17")

    def test_partial_frame(self):
        self.reject("write m 40 8", "write m 40 9", "9")

    def test_shared_byte(self):
        self.reject("write m 80 4", "write m 80 5", "84")

    def test_cost(self):
        self.reject("Entry := ⟨3,", "Entry := ⟨4,", "entry.implementation ≤ callback.stepBound")

    def test_missing_installation(self):
        self.reject('"reg", 16, [entry]', '"reg", 16, [entry, {entry with implementation := 4}]',
                    "table.effects = table.writers")

    def test_slot_clobber(self):
        self.reject("24 8 (fun _ => 255)", "16 8 (fun _ => 255)", "Runtime.readSlot")

    def test_ssa_bound(self):
        self.reject("VerifiedReturning leaf [] 1", "VerifiedReturning leaf [] 0", "leaf [] 0")

    def test_ledger(self):
        saved = json.loads((ROOT / "docs/runtime-callback-closure-ledger.json").read_text())
        old = json.loads((ROOT / "docs/indirect-scc-ledger.json").read_text())["linux-7.4"]
        reference = {(s["id"], s["caller"], s["ordinal"]) for s in old["sites"]
                     if s["binding"] == "ELF installation"}
        sites = [(s["id"], s["caller"], s["ordinal"]) for f in saved["fields"] for s in f["sites"]]
        self.assertEqual(len(sites), len(set(sites)))
        self.assertEqual(set(sites), reference)
        self.assertEqual(len(sites), saved["closed_sites"])
        if os.getenv("KLEAN_IR") and os.getenv("VMLINUX"):
            sys.path.insert(0, str(ROOT / "solver/flow"))
            import field_contract
            labels = {(f["installer"], f["phi"], f["byte_offset"]): (f["record"], f["field"])
                      for f in saved["fields"]}
            live = field_contract.verify_runtime(Path(os.environ["KLEAN_IR"]),
                                                 Path(os.environ["VMLINUX"]), labels)
            self.assertEqual(live, saved["fields"])
