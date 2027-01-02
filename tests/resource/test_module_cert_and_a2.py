"""Kernel replay for the module certificate, image witnesses and publication."""
import os
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[2]
FIXTURE = r"""import Solver.Certificate.ModuleCert
open Solver.Core Solver.Certificate Solver.Binary.NativeCells
open Solver.Resource.ConcurrentPublication Solver.Resource.DerivedResources

def platform : Platform :=
  ⟨.custom "example", .sc, Unit, Unit, Unit, Unit, Fin 3, Unit, Unit, Unit, Unit⟩

abbrev S := MachineState platform

def code : Solver.Machine.Image.Image :=
  ⟨32, [⟨32, ⟨#[90]⟩, 2, false, true⟩]⟩

-- The example control projection: one address per program point.
def pcOf (s : S) : Nat := 32 + (show Fin 3 from s.memorySys).val

def start : S :=
  ⟨fun _ => ⟨(), (), (), ()⟩, Solver.Machine.Image.load code (fun _ => 0),
    (0 : Fin 3), fun _ => (), (), (), ()⟩

def acquire : Label := .vis (.atomicRMW 0 8 1 0 1 .acquire)
def release (addr : PhysAddr) : Label := .vis (.memWrite 0 .atomic addr 1 0 .release)
def sleepCall : Label := .vis (.externalCall 0 "wait")
def store (addr : PhysAddr) : Label := .vis (.memWrite 0 .normal addr 2 1 .none)

def action : Action
  | .vis (.atomicRMW c p _ _ _ .acquire) => some ((c, p), true)
  | .vis (.memWrite c .atomic p _ _ .release) => some ((c, p), false)
  | _ => none

-- A concrete two-step trace. The selector accepts only index zero.
def edges (a b : Label) (p : Fin 3) : List (Label × Fin 3) :=
  if p = 0 then [(a, 1)] else if p = 1 then [(b, 2)] else []

def machine (a b : Label) : MachineSemantics platform where
  step s l t := ∃ p, (l, p) ∈ edges a b s.memorySys ∧ t = { s with memorySys := p }

def sample (a b : Label) (atomic : Bool := false) (entry : Fin 3 := 0)
    (name : String := "entry") : ModuleImage (machine a b) where
  name := name
  binary := { code with entry := 32 + entry.val }
  init := { start with memorySys := entry }
  loaded := Solver.Machine.Image.load_loaded (img := code) (by decide +kernel) (fun _ => 0)
  pc := pcOf
  atEntry := by rfl
  effects := by
    rintro s l t _ ⟨p, _, rfl⟩ addr changed
    exact (changed rfl).elim
  size := 3
  point s := s.memorySys
  edges := edges a b
  covers := by
    rintro s l t _ ⟨p, mem, rfl⟩
    exact mem
  live := by
    intro s _ ne
    obtain ⟨⟨l, p⟩, mem⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨l, _, p, mem, rfl⟩
  choose s k := ((edges a b s.memorySys)[k]?).map fun (l, p) =>
    (l, { s with memorySys := p })
  faithful := by
    intro s k l t ok
    obtain ⟨⟨e, p⟩, found, eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact ⟨p, List.mem_of_getElem? found, rfl⟩
  regions _ := [⟨0, ⟨#[]⟩, 64, true, false⟩]
  required p := p != 2
  maySleep sym := sym == "wait"
  context _ := ⟨.task, false, atomic⟩
  preemption _ := ⟨0, false, []⟩
  resource := action
  owner _ addr := if addr = 15 then .sharedRead else .exclusiveCpu 0

def cert (a b : Label) (atomic : Bool := false) : ModuleCert (sample a b atomic) where
  included _ := true
  before p := if p.val = 1 && decide (a = acquire) then [(0, 8)] else []
  rank p := 2 - p.val

def initial : Counterexample := ⟨[], some 0⟩
def second : Counterexample := ⟨[0], some 0⟩
def announce (cpu : CpuId) : Label := .vis (.memWrite cpu .atomic 4 1 1 .release)
def bytes (flag payload : UInt8) : S :=
  { start with memory := fun p => if p = 4 then flag else payload }
"""


def lean(source):
    return subprocess.run(
        ["lake", "env", "lean", "-j1", "-M4096", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT, input=FIXTURE + "\n" + source + "\n", text=True,
        env=dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1"),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )


class ModuleCertA2(unittest.TestCase):
    def test_positive_replay_and_verdicts(self):
        result = lean(r"""
example : ModuleSafe (sample acquire (release 8)) :=
  ModuleCert.check_sound (c := cert acquire (release 8)) (by decide +kernel)
example : (cert sleepCall .tau).check = true := by decide +kernel
example : (cert (store 12) .tau).check = true := by decide +kernel
example : check 8 8 8 8 = true := by decide +kernel
example : permits 0 4 5 7 (bytes 0 7) (announce 0) (bytes 1 7) = true := by decide +kernel
example : ¬ PublicationInv 4 5 7 (bytes 1 0) := by
  intro inv
  have bad : (0 : UInt8) = 7 := inv (by decide +kernel)
  contradiction
example : GenuineViolation (sample acquire (release 9)) second :=
  counterexample_sound (by decide +kernel)
-- A loaded image entered at 32 admits no supplied state away from that entry.
example (i : ModuleImage (machine acquire (release 9))) (entry : i.binary.entry = 32)
    (projection : i.pc = pcOf) : i.init ≠ { start with memorySys := (1 : Fin 3) } := by
  intro supplied
  have bound := i.atEntry
  rw [entry, projection, supplied] at bound
  exact absurd bound (by decide +kernel)
example : diagnose (sample sleepCall .tau true) none (some initial) = .VIOLATION := by
  decide +kernel
example : diagnose (sample .tau .tau) none none = .UNKNOWN := by decide +kernel
example : diagnose (sample .tau .tau)
    (some { cert .tau .tau with included := fun _ => false }) none = .PROOF_INVALID := by
  decide +kernel
example : diagnose (sample .tau .tau)
    (some { cert .tau .tau with rank := fun _ => 0 }) none = .INVARIANT_INSUFFICIENT := by
  decide +kernel
""")
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_link_at_call_target(self):
        result = lean(r"""
-- Link at the real post-call state, then use the safe provider.
def caller := sample sleepCall .tau
def provider := sample sleepCall .tau false 1 "wait"

def providerProof : ModuleCert provider where
  included _ := true
  before _ := []
  rank p := 2 - p.val

theorem call_target {s t : S} {cpu sym}
    (step : (machine sleepCall .tau).step s (.vis (.externalCall cpu sym)) t) :
    s.memorySys = (0 : Fin 3) ∧ sym = "wait" ∧ t = { s with memorySys := (1 : Fin 3) } := by
  obtain ⟨p, mem, rfl⟩ := step
  unfold edges at mem
  split at mem
  · rename_i zero
    simp [sleepCall] at mem
    exact ⟨zero, mem.1.2, by rw [mem.2]⟩
  · split at mem <;> simp at mem

theorem bound : SafeWorld [provider] := by
  refine module_link_safe (world := []) ⟨by simp, by simp, by simp⟩
    ⟨provider, rfl, by simp, providerProof, by decide +kernel, ?_⟩
  intro s cpu sym t path step
  have nonzero : s.memorySys ≠ (0 : Fin 3) := by
    refine Reachable.invariant_induction (Inv := fun x => x.memorySys ≠ (0 : Fin 3))
      (by change (1 : Fin 3) ≠ 0; decide +kernel) ?_ s path
    rintro a l b _ ⟨p, mem, rfl⟩
    change p ≠ 0
    unfold edges at mem
    split at mem
    · simp at mem; rw [mem.2]; decide
    · split at mem
      · simp at mem; rw [mem.2]; decide
      · contradiction
  exact (nonzero (call_target step).1).elim

example : SafeWorld [caller, provider] := by
  refine module_link_safe bound
    ⟨caller, rfl, by decide +kernel, cert sleepCall .tau, by decide +kernel, ?_⟩
  intro s cpu sym t path step
  obtain ⟨_, rfl, rfl⟩ := call_target step
  have shape : s = { start with memorySys := s.memorySys } := by
    refine Reachable.invariant_induction
      (Inv := fun x => x = { start with memorySys := x.memorySys }) rfl ?_ s path
    rintro a l b eq ⟨p, _, rfl⟩
    rw [eq]
  refine ⟨provider, by simp, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · rw [shape]; rfl
  · intro _
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
""")
        self.assertEqual(result.returncode, 0, result.stdout)

    def reject(self, proposition):
        result = lean(f"example : {proposition} := by decide +kernel")
        output = result.stdout
        self.assertEqual(result.returncode, 1, output)
        self.assertNotRegex(output.lower(), r"out of memory|excessive memory|killed|timeout")
        errors = [line for line in output.splitlines() if ": error" in line]
        self.assertEqual(len(errors), 1, output)
        self.assertIn("error: Tactic `decide` proved that the proposition", output)
        self.assertIn("is false", output)

    def test_sleep_in_atomic_context(self):
        self.reject("(cert sleepCall .tau true).check = true")

    def test_wrong_lock_same_count(self):
        self.reject("(cert acquire (release 9)).check = true")

    def test_last_byte_unauthorized(self):
        self.reject("(cert (store 14) .tau).check = true")

    def test_immutable_code(self):
        self.reject("(cert (store 32) .tau).check = true")

    def test_unaligned_cell(self):
        self.reject("check 8 16 9 8 = true")

    def test_one_past_pointer(self):
        self.reject("check 8 8 16 8 = true")

    def test_publication_wrong_owner(self):
        self.reject("permits 0 4 5 7 (bytes 0 7) (announce 1) (bytes 1 7) = true")

    def test_publication_breaks_invariant(self):
        self.reject("permits 0 4 5 7 (bytes 0 0) (announce 1) (bytes 1 0) = true")

    def test_unreachable_witness(self):
        self.reject("checkCounterexample (sample acquire (release 9)) ⟨[1], some 0⟩ = true")

    def test_reachable_safe_witness(self):
        self.reject("checkCounterexample (sample acquire (release 8)) second = true")

    def test_non_entry_initial_state(self):
        self.reject("pcOf { start with memorySys := (1 : Fin 3) } = code.entry")

    def test_non_decreasing_rank(self):
        self.reject("({ cert .tau .tau with rank := fun _ => 0 } : "
                    "ModuleCert (sample .tau .tau)).check = true")


if __name__ == "__main__":
    unittest.main()
