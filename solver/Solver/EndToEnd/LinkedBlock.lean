import Solver.Certificate.LinkedBlock

/-! Concrete entry, execution and loader agreement for straight-line blocks. -/
namespace Solver.EndToEnd.LinkedBlock
open Solver.Core Solver.Isa.Jit X86

variable {p : Platform}

def Closed (pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId),
    let start := entry s i pc xs
    let trace := List.replicate xs.length Label.tau
    ContractSatisfied (machine p i true) start (contract p i) ∧
    ∃ t, Steps (machine p i true) start trace t ∧
      Steps (machine p i false) start trace t ∧ code t i = []

/-- The byte payload both linked receipts carry: the block is nonempty and
its flattened bytes are the raw bytes. -/
def Payload (raw : List UInt8) (xs : Block) : Prop :=
  xs ≠ [] ∧ xs.flatten = raw.map UInt8.toBitVec

/-- Any acceptance test whose first conjunct is nonemptiness, as both the
block and graph accept tests are. -/
theorem nonempty_of_accept {xs : Block} {rest : Bool}
    (ok : (!xs.isEmpty && rest) = true) : xs ≠ [] := by
  intro h; simp [h] at ok

theorem closed {pc : Nat} {xs : Block} (ok : accept pc xs = true) : Closed pc xs := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at ok
  intro p s i
  have good : Good (entry s i pc xs) i := by
    simp only [Good, entry, cpu_install, code_install]
    exact ⟨rfl, ok.2, fun _ => ⟨rfl, fetched _ _ _ ok.1.2⟩⟩
  refine ⟨verified good, ?_⟩
  have run := good.execution
  rw [show code (entry s i pc xs) i = xs from code_install ..] at run
  exact run

open Solver.Machine.Image in
/-- The contract is unconditional on the concrete slice. Its loader corollary
also applies to every larger file with this window, for any prior memory. -/
def Receipt (pc : Nat) (raw : List UInt8) (xs : Block) : Prop :=
  Payload raw xs ∧ Closed pc xs ∧
  ∀ file img, parse file false = some img →
    window img (fun _ => true) pc raw.length = some raw →
    ∀ before, ∀ (p : Platform) (s : State p) (i : CpuId),
      let c := cpu (entry s i pc xs) i
      X64.fetch c raw.length = (Solver.Machine.Image.fetch
        (load img before) pc raw.length).map UInt8.toBitVec

open Solver.Machine.Image in
theorem entry_loaded {pc : Nat} {raw : List UInt8} {xs : Block}
    (bound : pc + xs.flatten.length ≤ 2^64) (bytes : xs.flatten = raw.map UInt8.toBitVec)
    (s : State p) (i : CpuId) {file img} (parsed : parse file false = some img)
    (w : window img (fun _ => true) pc raw.length = some raw) (before : PhysicalMemory) :
    X64.fetch (cpu (entry s i pc xs) i) raw.length =
      (Solver.Machine.Image.fetch (load img before) pc raw.length).map UInt8.toBitVec := by
  rw [((load_loaded (parse_check parsed) before).sealed _).fetch_eq w, ← bytes,
    ← show xs.flatten.length = raw.length by rw [bytes, List.length_map]]
  simp only [entry, cpu_install]
  exact fetched _ _ _ bound

open Solver.Machine.Image in
theorem replay {pc : Nat} {raw : List UInt8} {xs : Block}
    (ok : accept pc xs = true) (bytes : xs.flatten = raw.map UInt8.toBitVec) :
    Receipt pc raw xs := by
  refine ⟨⟨nonempty_of_accept (Bool.and_eq_true_iff.mp ok).1, bytes⟩, closed ok, ?_⟩ <;>
    simp only [accept, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq] at ok
  exact fun _ _ parsed w before _ s i => entry_loaded ok.1.2 bytes s i parsed w before

end Solver.EndToEnd.LinkedBlock
