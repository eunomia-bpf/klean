"""A ledger replay is deterministic. With CROSSLAYER_TARGET_DIR, re-read all
three installed objects and independently compare the instruction witnesses.
"""
import json
import os
from pathlib import Path
import unittest

from solver.flow.cross_layer_unbounded import (
    FIELDS, LEDGER, emit, extract, relocations, replay, signatures,
)


# Replay a valid declaration first. Change the statement, preserving its
# type and the original proof. Only a kernel declTypeMismatch counts.
NEGATIVE = r"""
open Lean Solver.Core Solver.CallGraph

def flipFirst (xs : Payload) : Payload :=
  if h : 0 < xs.size then xs.set 0 (xs[0] ^^^ 1) else xs

def byteFault : LinkedBindingCert :=
  let l := extracted.lib
  let m := l.marshal
  let bs := m.code.headD []
  let changed := (bs.headD 0 ^^^ 1) :: bs.drop 1
  { extracted with lib := { l with marshal := { m with code := changed :: m.code.drop 1 } } }

def targetFault : LinkedBindingCert :=
  let k := extracted.os
  { extracted with os := { k with target := { k.target with entry := k.target.entry + 1 } } }

def expected (p : Payload) (n : Nat) := p.extract 0 n
def corrupted (p : Payload) (n : Nat) := flipFirst (expected p n)
def inside (p : Payload) (n : Nat) := n ≤ p.size
def overrun (p : Payload) (n : Nat) := n ≤ p.size + 1

theorem observable (p : Payload) (n : Nat) (f : Frame) (h : inside p n) (ok : f.Valid) :
    Total ⟨linked, p, n, f, .copy, none⟩ n (expected p n) none :=
  (linked_success p n f h ok).1

def stepMemory (q : Request) (m : PhysicalMemory) (c : Cursor) (out : Payload) (raw : Int) :=
  store q m (.sysret c out raw)

def clobber (q : Request) (m : PhysicalMemory) (c : Cursor) (out : Payload) (raw : Int) :=
  fun a => stepMemory q m c out raw a ^^^ 1

theorem sysret_frame (q : Request) (m : PhysicalMemory) (c : Cursor) (out : Payload)
    (raw : Int) (ok : q.frame.Valid) :
    Separation.Agree q.frame.visible (stepMemory q m c out raw) m := by
  intro a visible
  have disjoint := ok.separate a
  rw [stepMemory, store]
  apply ByteEffects.write_frame
  exact fun h => disjoint (.inl (Nat.lt_of_lt_of_le h (Nat.min_le_left _ _))) (.inr visible)

def smashed (a : ABIState AMD64 Nat) (pc : Nat) (value : Int) :=
  let b := returned a pc value
  { b with regs := fun r => if r = AMD64.rbx then b.regs r + 1 else b.regs r }

theorem saved (a : ABIState AMD64 Nat) (pc : Nat) (v : Int) :
    (sysVAMD64 Nat).PreservesCalleeSaved a (returned a pc v) := by
  intro reg h
  cases reg <;> first | rfl | simp [sysVAMD64] at h

def stationary (_ _ : Nat) : Nat := 0
def swallowed (limit : Nat) (raw : Int) : Int × Option Nat :=
  if raw < 0 then (0, none) else translate limit raw

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let cases := [
    ("instruction", `binding_checked, `extracted, `byteFault),
    ("target", `binding_checked, `extracted, `targetFault),
    ("output", `observable, `expected, `corrupted),
    ("frame", `sysret_frame, `stepMemory, `clobber),
    ("register", `saved, `Solver.Certificate.CrossLayerUnbounded.returned, `smashed),
    ("bounds", `observable, `inside, `overrun),
    ("rank", `Solver.Certificate.CrossLayerUnbounded.rank_decreases,
      `Solver.Certificate.CrossLayerUnbounded.remaining, `stationary),
    ("errno", `Solver.Certificate.CrossLayerUnbounded.translate_error,
      `Solver.Certificate.CrossLayerUnbounded.translate, `swallowed)]
  for (tag, name, old, replacement) in cases do
    let .thmInfo thm ← getConstInfo name | throwError "expected theorem"
    let changed := thm.type.replace fun e =>
      if e.isConstOf old then some (mkConst replacement) else none
    if changed == thm.type then throwError "no substitution: {tag}"
    let check := fun type => env.addDeclCore (Core.getMaxHeartbeats opts).toUSize
      (maxRecDepth.get opts).toUSize (.thmDecl { thm with
        name := `Replay, type, value := mkConst name }) none
    match check thm.type with
    | .error e => throwKernelException e
    | .ok _ => pure ()
    match check changed with
    | .error (.declTypeMismatch ..) => IO.println s!"REJECTED {tag} Kernel.Exception.declTypeMismatch"
    | .error e => throwKernelException e
    | .ok _ => throwError "kernel accepted mutation: {tag}"
"""


class CrossLayerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        ledger = json.loads(LEDGER.read_text())
        ref = ledger["binding"]
        if "CROSSLAYER_TARGET_DIR" in os.environ:
            root = Path(os.environ["CROSSLAYER_TARGET_DIR"])
            files = {layer: root / ledger["images"][layer]["file"] for layer in FIELDS}
            actual, _ = extract(files, ledger["profile"])
        else:
            actual = ref
        cls.ledger = ledger
        cls.report = replay(emit(ref, actual) + NEGATIVE)
        print(cls.report, end="")

    def test_universal(self):
        self.assertEqual(self.ledger["theorems"], signatures())
        self.assertEqual(self.ledger["relocations"], relocations(self.ledger["binding"]))
        for name in ("binding_checked", "linked_success", "linked_failure", "linked_installed",
                     "linked_every_length", "linked_batch", "linked_read_stream",
                     "cross_layer_satisfiable_forall_len"):
            self.assertIn(name + "' depends on axioms", self.report)

    def rejected(self, tag):
        self.assertIn(f"REJECTED {tag} Kernel.Exception.declTypeMismatch", self.report.splitlines())

    def test_instruction_byte(self):
        self.rejected("instruction")

    def test_exit_target(self):
        self.rejected("target")

    def test_output_corruption(self):
        self.rejected("output")

    def test_caller_frame(self):
        self.rejected("frame")

    def test_callee_saved(self):
        self.rejected("register")

    def test_bounds(self):
        self.rejected("bounds")

    def test_non_decreasing_rank(self):
        self.rejected("rank")

    def test_swallowed_error(self):
        self.rejected("errno")


if __name__ == "__main__":
    unittest.main()
