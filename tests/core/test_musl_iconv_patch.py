"""Verified musl 1.2.5 iconv.c patch: live Clang/IR checks plus Lean
kernel tamper rejections. No regular expressions are used anywhere.

Live mode (MUSL_SRC_DIR set) runs solver/flow/patch_verify.py against
the real upstream tree. Offline mode (MUSL_SRC_DIR unset or empty)
checks only the patch file itself and the Lean calculus, so CI without
the musl tree still exercises the kernel proofs.
"""

import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]
PATCH = ROOT / "patches" / "musl-1.2.5-iconv-euc-kr-utf8-bounds.patch"
LEDGER = ROOT / "docs" / "verified-patch-ledger.json"
LEAN = ["lake", "env", "lean", "-j1", "-M4096", "-DwarningAsError=true"]
HEADER = "import Solver.Certificate.PatchEquiv\nopen Solver.Certificate.PatchEquiv\n"
TARBALL_SHA256 = "a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4"
OLD_GUARD = "if (c >= 93 || c>=0xc6-0x81 && d>0x52)"
NEW_GUARD = "if (c >= 93 || c > 0xc6-0x81 || (c == 0xc6-0x81 && d > 0x52))"
NEW_STEP_GUARD = "if (k>4) goto ilseq;"


def lean_stdin(source):
    return subprocess.run(
        [*LEAN, "--stdin"], cwd=ROOT, text=True, input=source,
        env=dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1"),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )


def lean_file(target):
    return subprocess.run(
        [*LEAN, target], cwd=ROOT, text=True,
        env=dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1"),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )


class PatchFile(unittest.TestCase):
    def setUp(self):
        self.text = PATCH.read_text(encoding="utf-8")
        self.lines = self.text.splitlines()

    def test_patch_touches_only_iconv(self):
        headers = [line for line in self.lines
                   if line.startswith("--- ") or line.startswith("+++ ")]
        self.assertEqual(headers, ["--- a/src/locale/iconv.c",
                                   "+++ b/src/locale/iconv.c"])

    def test_patch_contains_both_fixes(self):
        self.assertIn("-" + "\t\t\t\t" + OLD_GUARD, self.lines)
        self.assertIn("+" + "\t\t\t\t" + NEW_GUARD, self.lines)
        self.assertIn("+" + "\t\t\t" + NEW_STEP_GUARD, self.lines)
        idx = [i for i, line in enumerate(self.lines)
               if line.startswith(" ") and line.strip() == "*out += k;"]
        self.assertEqual(len(idx), 1)
        self.assertEqual(self.lines[idx[0] - 1], "+" + "\t\t\t" + NEW_STEP_GUARD)

    def test_patch_dry_run_against_fixture(self):
        import tempfile
        with tempfile.TemporaryDirectory() as work:
            src = Path(work) / "src" / "locale"
            src.mkdir(parents=True)
            fixture = (
                "\t\t\tif (c >= 93 || d >= 94) {\n"
                "\t\t\t\tc += (0xa1-0x81);\n"
                "\t\t\t\td += 0xa1;\n"
                "\t\t\t\t" + OLD_GUARD + "\n"
                "\t\t\t\t\tgoto ilseq;\n"
                "\t\t\t\tif (d-'A'<26) d = d-'A';\n"
                "\t\t\t\tchar tmp[4];\n"
                "\t\t\t\tk = wctomb_utf8(tmp, c);\n"
                "\t\t\t\tif (*outb < k) goto toobig;\n"
                "\t\t\t\tmemcpy(*out, tmp, k);\n"
                "\t\t\t} else k = wctomb_utf8(*out, c);\n"
                "\t\t\t*out += k;\n"
                "\t\t\t*outb -= k;\n"
                "\t\t\tbreak;\n"
            )
            (src / "iconv.c").write_text(fixture, encoding="utf-8")
            with open(PATCH, "rb") as fh:
                proc = subprocess.run(["patch", "-p1", "--dry-run"], cwd=work,
                                      stdin=fh, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT, text=True)
            self.assertEqual(proc.returncode, 0, proc.stdout)
            with open(PATCH, "rb") as fh:
                proc = subprocess.run(["patch", "-p1"], cwd=work,
                                      stdin=fh, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT, text=True)
            self.assertEqual(proc.returncode, 0, proc.stdout)
            patched = (src / "iconv.c").read_text(encoding="utf-8")
            self.assertIn(NEW_GUARD, patched)
            self.assertEqual(patched.count(NEW_STEP_GUARD), 1)

    def test_ledger_provenance(self):
        ledger = json.loads(LEDGER.read_text(encoding="utf-8"))
        self.assertEqual(ledger["tarball_sha256"], TARBALL_SHA256)
        self.assertEqual(ledger["upstream_commits"], [
            "e5adcd97b5196e29991b524237381a0202a60659",
            "c47ad25ea3b484e10326f933e927c0bc8cded3da"])
        self.assertEqual(ledger["patch"], "patches/musl-1.2.5-iconv-euc-kr-utf8-bounds.patch")
        self.assertEqual(ledger["pre_fix_counterexample"]["input"], "(0xc8, 0x41)")
        self.assertEqual(ledger["pre_fix_counterexample"]["mapped"], "0xd83a")
        self.assertIn("icmp ugt i64 ..., 4", ledger["ir_diff"]["post_only"])
        self.assertTrue(ledger["assumption_boundary"])


class LiveClang(unittest.TestCase):
    def test_live_clang_ir_diff(self):
        musl = os.environ.get("MUSL_SRC_DIR", "")
        if not musl:
            self.skipTest("MUSL_SRC_DIR not set (offline CI mode)")
        proc = subprocess.run(
            ["python3", "solver/flow/patch_verify.py", musl], cwd=ROOT,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertEqual(proc.returncode, 0, proc.stdout)
        report = json.loads(proc.stdout)
        self.assertEqual(report["tarball_sha256"], TARBALL_SHA256)
        self.assertIn("icmp ugt i64 ..., 4", report["ir_diff"]["post_only"])
        self.assertIn("icmp ugt i32 ..., 69", report["ir_diff"]["post_only"])
        self.assertIn("icmp ugt i32 ..., 68", report["ir_diff"]["pre_only"])


class LeanCalculus(unittest.TestCase):
    def test_patch_equiv_builds(self):
        proc = lean_file("solver/Solver/Certificate/PatchEquiv.lean")
        self.assertEqual(proc.returncode, 0, proc.stdout)

    def test_positive_controls(self):
        result = lean_stdin(HEADER + """
example : cntLe [1, 2, 3] 2 = 2 := by decide
example : shift [1, 2, 3] 10 2 = 12 := by decide
example : cntLe [5, 5, 5] 5 = 3 := by decide
example : (UInt64.ofNat 5) ≤ (UInt64.ofNat 5) + (UInt64.ofNat 2) :=
  Solver.Certificate.PatchEquiv.out_le_out_add
    (maxStep := 4) (k := UInt64.ofNat 2) (out := UInt64.ofNat 5)
    (outb := UInt64.ofNat 10) ⟨by decide, by decide, by decide⟩
example : ¬ (1 : UInt64) ≤ 1 + UInt64.ofNat (2 ^ 64 - 1) := by decide
""")
        self.assertEqual(result.returncode, 0, result.stdout)

    def reject(self, source):
        result = lean_stdin(HEADER + source + "\n")
        output = result.stdout
        self.assertNotEqual(result.returncode, 0, output)
        self.assertNotIn("excessive memory consumption", output.lower())
        errors = [line for line in output.splitlines() if ": error" in line]
        self.assertEqual(len(errors), 1, output)
        self.assertIn("error: Tactic `decide` proved that the proposition", output)
        self.assertIn("is false", output)

    def test_tamper_cnt_le(self):
        self.reject("example : cntLe [1, 2, 3] 2 = 4 := by decide")

    def test_tamper_shift(self):
        self.reject("example : shift [1, 2, 3] 10 2 = 13 := by decide")

    def test_tamper_cnt_le_duplicates(self):
        self.reject("example : cntLe [5, 5, 5] 5 = 2 := by decide")

    def test_tamper_shift_shifted(self):
        self.reject("example : shift [10, 20] 0 15 = 2 := by decide")

    def test_tamper_step_bound(self):
        self.reject("example : (UInt64.ofNat 5).toNat ≤ 4 := by decide")

    def test_tamper_budget_bound(self):
        self.reject(
            "example : (UInt64.ofNat 2).toNat ≤ 4 ∧ "
            "(UInt64.ofNat 5).toNat ≤ (UInt64.ofNat 4).toNat := by decide")

    def test_tamper_unguarded_underflow(self):
        self.reject(
            "example : (1 : UInt64) ≤ 1 + UInt64.ofNat (2 ^ 64 - 1) := by decide")

    def test_tamper_zero_step_strict_decrease(self):
        self.reject(
            "example : (UInt64.ofNat 10).toNat - (UInt64.ofNat 0).toNat "
            "< (UInt64.ofNat 10).toNat := by decide")

    def test_tamper_range_guard(self):
        self.reject(
            "example : (69 < 32 ∧ 82 < 93) ∨ "
            "(69 ≤ 69 ∧ 69 < 93 ∧ 100 ≤ 82) := by decide")


if __name__ == "__main__":
    unittest.main()
