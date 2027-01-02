"""Kernel reduction must refute each concrete counterexample."""

import os
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[2]
LEAN = ["lake", "env", "lean", "-j1", "-M8192", "-DwarningAsError=true"]
HEADER = """import Solver.Core.CallerContracts
import Solver.Resource.Capabilities
open Solver.Core ByteEffects Separation CallerContracts
open Solver.Resource ContextTyping Capabilities
"""


def lean(target, source=None):
    return subprocess.run(
        [*LEAN, target], cwd=ROOT, text=True, input=source,
        env=dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1"),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )


class ClassA1(unittest.TestCase):
    def test_proofs(self):
        result = lean("tests/core/ClassA1.lean")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("two_calls", result.stdout)

    def reject(self, source):
        result = lean("--stdin", HEADER + source + "\n")
        output = result.stdout
        self.assertNotEqual(result.returncode, 0, output)
        self.assertNotIn("excessive memory consumption", output.lower())
        errors = [line for line in output.splitlines() if ": error" in line]
        self.assertEqual(len(errors), 1, output)
        self.assertIn("error: Tactic `decide` proved that the proposition", output)
        self.assertIn("is false", output)

    def test_sleep(self):
        for kind, masked, atomic, depth in [
            ("task", "false", "true", 0), ("task", "false", "false", 1),
            ("task", "true", "false", 0), ("softirq", "false", "false", 0),
            ("hardirq", "false", "false", 0), ("nmi", "false", "false", 0),
        ]:
            with self.subTest(kind=kind, masked=masked, atomic=atomic, depth=depth):
                self.reject(f"""
example : Permitted (Token := Nat) ⟨[1], true⟩ ⟨.{kind}, {masked}, {atomic}⟩
    ⟨{depth}, false, []⟩ [1] := by decide +kernel
""")

    def test_escalation(self):
        self.reject("""
example : Permitted (Token := Nat) ⟨[1, 3], false⟩ ⟨.task, false, false⟩
    ⟨0, false, []⟩ [1, 2] := by decide +kernel
""")

    def test_overlap(self):
        # Specialize the proposed frame at the first overlapping byte.
        self.reject("""
def before : PhysicalMemory := fun _ => 0
def after := write before 0 4 (fun _ => 1)
example : Agree (span 3 4) after before := by
  intro p seen
  by_cases eq : p = 3
  · subst p
    change after 3 = before 3
    decide +kernel
  · apply write_frame
    intro hit
    have left := (span_linear (base := 0) (width := 4) (by decide)).mp hit
    have right := (span_linear (base := 3) (width := 4) (by decide)).mp seen
    apply eq
    rw [← UInt64.toNat_inj]
    simp only [UInt64.toNat_ofNat] at *
    omega
""")

    def test_write_outside(self):
        # The second byte violates the authority premise of write_visible_frame.
        self.reject("""
example : Within (span 7 2) (span 7 1) := by
  intro p hit
  by_cases eq : p = 8
  · subst p
    decide +kernel
  · have actual := (span_linear (base := 7) (width := 2) (by decide)).mp hit
    apply (span_linear (base := 7) (width := 1) (by decide)).mpr
    rw [← UInt64.toNat_inj] at eq
    simp only [UInt64.toNat_ofNat] at *
    omega
""")

    def test_mismatched_calls(self):
        self.reject("""
def first (P : Platform) : Spec P Unit Nat :=
  ⟨fun _ _ => True, fun _ _ n _ => n = 0, fun _ _ => True, fun _ => False⟩
def second (P : Platform) : Spec P Nat Unit :=
  ⟨fun n _ => n = 1, fun _ _ _ _ => True, fun _ _ => True, fun _ => False⟩
example {P : Platform} {f : Body P Unit Nat} {g : Body P Nat Unit}
    (left : Implements f (first P)) (right : Implements g (second P)) :
    Implements (CallerContracts.seq f g) ((first P).seq (second P)) := by
  apply left.seq right
  intro _ _ mid _ post
  change mid = 0 at post
  change mid = 1
  rw [post]
  decide +kernel
""")

    def test_widening(self):
        self.reject("""
example : Kind.nmi.join .task = .task := by decide +kernel
""")


if __name__ == "__main__":
    unittest.main()
