"""Kernel-checked positive and negative tests for Solver.Machine.EdslBridge.

Positive statements are proved in tests/machine/EdslBridge.lean with
`decide +kernel` (and upstream invariant constructors). Negative statements
below assert the *wrong* value is `true`; each must be rejected by the Lean
kernel when elaborated with `decide +kernel` under `lake env lean`. This
catches a bridge that is accidentally vacuous: if the projection returned
a constant, the positive and negative statements would agree.
"""

import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HEADER = "import Solver.Machine.EdslBridge\nimport Solver.Machine.Image\n"
LEAN_ENV = {"LAKE_JOBS": "1", "LEAN_NUM_THREADS": "1"}


def run_lean(source: str) -> subprocess.CompletedProcess:
    import os

    env = {**os.environ, **LEAN_ENV}
    return subprocess.run(
        ["lake", "env", "lean", "-j1", "-M8192", "-DwarningAsError=true", "--stdin"],
        input=source,
        text=True,
        capture_output=True,
        cwd=ROOT,
        env=env,
        timeout=300,
    )


class EdslBridgeTest(unittest.TestCase):
    def test_positive_file_passes(self):
        result = run_lean(
            "import Solver.Machine.EdslBridge\n"
            + Path(ROOT / "tests/machine/EdslBridge.lean")
            .read_text()
            .removeprefix("import Solver.Machine.EdslBridge\nimport Solver.Machine.Image\n")
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_negative_segment_byte_rejected(self):
        # The byte at offset 1 is 20, not 30.
        result = run_lean(
            HEADER
            + "example : (Solver.Machine.EdslBridge.segmentOf "
            "⟨0, 4096, 4, 4, 5, 4096⟩ [10#8, 20#8, 30#8, 40#8]).byte 4097 = 30 "
            ":= by decide +kernel\n"
        )
        self.assertNotEqual(result.returncode, 0, "kernel accepted a wrong segment byte")

    def test_negative_physical_byte_rejected(self):
        # A mapped cell holds 42, not 43.
        result = run_lean(
            HEADER
            + "example : Solver.Machine.EdslBridge.physical "
            "⟨fun a => if a = 3#64 then some ⟨42#8, EDSL.OS.AddressSpace.readWrite⟩ "
            "else none⟩ (UInt64.ofNat 3) = 43 := by decide +kernel\n"
        )
        self.assertNotEqual(result.returncode, 0, "kernel accepted a wrong physical byte")

    def test_negative_unmapped_rejected(self):
        # An unmapped address projects to 0, not 1.
        result = run_lean(
            HEADER
            + "example : Solver.Machine.EdslBridge.physical "
            "EDSL.OS.AddressSpace.empty (UInt64.ofNat 7) = 1 := by decide +kernel\n"
        )
        self.assertNotEqual(result.returncode, 0, "kernel accepted a wrong unmapped projection")

    def test_negative_popcount_rejected(self):
        # 0b1011 has three set bits, not two.
        result = run_lean(
            HEADER
            + "example : EDSL.WordMath.cardinality (0b1011#64 : BitVec 64) = 2 "
            ":= by decide +kernel\n"
        )
        self.assertNotEqual(result.returncode, 0, "kernel accepted a wrong popcount")

    def test_negative_negation_rejected(self):
        # Negating 1 in 32 bits gives 4294967295, not 4294967294.
        result = run_lean(
            HEADER
            + "example : (-(1#32 : BitVec 32)).toNat = 4294967294 := by decide +kernel\n"
        )
        self.assertNotEqual(result.returncode, 0, "kernel accepted a wrong negation")

    def test_no_forbidden_constructs(self):
        for path in (ROOT / "solver/Solver/Machine/EdslBridge.lean",
                     ROOT / "tests/machine/EdslBridge.lean"):
            source = path.read_text()
            for lineno, line in enumerate(source.splitlines(), 1):
                if line.lstrip().startswith(("--", "/-", "-/")) or line.lstrip().endswith("-/"):
                    continue
                for token in ("sorry", "admit", "native_decide", "bv_decide",
                              "import re", "littlefisher"):
                    self.assertNotIn(token, line, f"{token} at {path}:{lineno}")

    def test_no_endtoend_import(self):
        imports = [line for line in
                   (ROOT / "solver/Solver/Machine/EdslBridge.lean").read_text().splitlines()
                   if line.startswith("import ")]
        self.assertFalse(any("EndToEnd" in line for line in imports), imports)

    def test_ci_has_no_blocking_digest_gate(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        self.assertNotIn("sha256sum -c", ci)


if __name__ == "__main__":
    unittest.main()
