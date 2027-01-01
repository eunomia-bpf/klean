#!/usr/bin/env python3
"""Tests for scripts/audit_tcb.py (generic PrivAsmTCB receipt audit)."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "audit_tcb.py"
sys.path.insert(0, str(ROOT / "scripts"))
import audit_tcb  # noqa: E402


def write_receipt(directory, name, data):
    path = Path(directory) / name
    path.write_text(json.dumps(data), encoding="utf-8")
    return path


class AuditReceiptTests(unittest.TestCase):
    def test_discharge_shape(self):
        with tempfile.TemporaryDirectory() as d:
            p = write_receipt(d, "asm.json", {
                "counts": {"sites": 10, "PrivAsmTCB": 3},
                "residual_debt": {"IsaContractDebt": 2, "MissingDeviceSemantics": 1},
                "tcb_reasons": {"unsupported": 3},
            })
            total, categories, templates, warnings = audit_tcb.audit_receipt(p)
        self.assertEqual(total, 3)
        self.assertEqual(categories, {"IsaContractDebt": 2,
                                      "MissingDeviceSemantics": 1,
                                      "unsupported": 3})
        self.assertEqual(templates, {})
        self.assertEqual(warnings, [])

    def test_template_shape_and_mismatch_warning(self):
        with tempfile.TemporaryDirectory() as d:
            p = write_receipt(d, "sweep.json", {
                "counts": {"PrivAsmTCB": 5},
                "unresolved_templates": {"rdmsr %%rax": 4},
            })
            total, _, templates, warnings = audit_tcb.audit_receipt(p)
        self.assertEqual(total, 5)
        self.assertEqual(templates, {"rdmsr %%rax": 4})
        self.assertEqual(len(warnings), 1)
        self.assertIn("sum to 4", warnings[0])

    def test_bare_and_missing_counts(self):
        with tempfile.TemporaryDirectory() as d:
            p = write_receipt(d, "bare.json", {"PrivAsmTCB": 7})
            self.assertEqual(audit_tcb.audit_receipt(p)[0], 7)
            bad = write_receipt(d, "bad.json", {"counts": {"sites": 1}})
            with self.assertRaises(ValueError):
                audit_tcb.audit_receipt(bad)
            malformed = Path(d) / "malformed.json"
            malformed.write_text("{not json", encoding="utf-8")
            with self.assertRaises(ValueError):
                audit_tcb.audit_receipt(malformed)


class CliTests(unittest.TestCase):
    def run_cli(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), *map(str, args)],
                              capture_output=True, text=True, check=False)

    def test_baseline_pass_and_fail(self):
        with tempfile.TemporaryDirectory() as d:
            p = write_receipt(d, "r.json", {"counts": {"PrivAsmTCB": 3}})
            ok = self.run_cli(p, "--baseline", 3)
            self.assertEqual(ok.returncode, 0, ok.stderr)
            self.assertIn("PrivAsmTCB total: 3", ok.stdout)
            over = self.run_cli(p, "--baseline", 2)
            self.assertEqual(over.returncode, 1)
            self.assertIn("exceeds baseline 2", over.stderr)

    def test_multiple_receipts_aggregate_deterministically(self):
        with tempfile.TemporaryDirectory() as d:
            a = write_receipt(d, "a.json", {
                "counts": {"PrivAsmTCB": 2},
                "residual_debt": {"IsaContractDebt": 2}})
            b = write_receipt(d, "b.json", {
                "counts": {"PrivAsmTCB": 1},
                "residual_debt": {"IsaContractDebt": 1}})
            first = self.run_cli(a, b)
            second = self.run_cli(b, a)
        self.assertEqual(first.returncode, 0, first.stderr)
        self.assertIn("PrivAsmTCB total: 3", first.stdout)
        self.assertIn("IsaContractDebt: 3", first.stdout)
        # Aggregation is order-independent; only per-file listing order follows args.
        self.assertIn("IsaContractDebt: 3", second.stdout)

    def test_json_output(self):
        with tempfile.TemporaryDirectory() as d:
            p = write_receipt(d, "r.json", {"counts": {"PrivAsmTCB": 2},
                                            "residual_debt": {"IsaContractDebt": 2}})
            result = self.run_cli(p, "--json")
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["total"], 2)
        self.assertEqual(report["categories"], {"IsaContractDebt": 2})


if __name__ == "__main__":
    unittest.main()
