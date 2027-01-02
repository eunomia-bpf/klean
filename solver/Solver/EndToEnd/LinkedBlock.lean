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
  xs ≠ [] ∧ xs.flatten = raw.map UInt8.toBitVec ∧ Closed pc xs ∧
  ∀ file img, parse file false = some img →
    window img (fun _ => true) pc raw.length = some raw →
    ∀ before, ∀ (p : Platform) (s : State p) (i : CpuId),
      let c := cpu (entry s i pc xs) i
      X64.fetch c raw.length = (Solver.Machine.Image.fetch
        (load img before) pc raw.length).map UInt8.toBitVec

/-- The closed execution carried by a receipt, without its loader clause. -/
theorem Receipt.closed {pc : Nat} {raw : List UInt8} {xs : Block}
    (receipt : Receipt pc raw xs) : Closed pc xs :=
  receipt.2.2.1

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
  refine ⟨?_, bytes, closed ok, ?_⟩ <;> simp only [accept, Bool.and_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at ok
  · exact ok.1.1
  · exact fun _ _ parsed w before _ s i => entry_loaded ok.1.2 bytes s i parsed w before

/-! ### Step bounds for straight-line blocks -/

/-- Every execution from the entry stops after exactly the recorded instruction count. -/
def Bounded (pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId), BoundedFrom (entry s i pc xs) i xs.length

theorem Closed.bounded {pc : Nat} {xs : Block} (closed : Closed pc xs) : Bounded pc xs := by
  intro p s i
  have ok : Good (entry s i pc xs) i := (closed p s i).1.initPre
  simpa only [entry, code_install] using ok.bounded

theorem Receipt.bounded {pc : Nat} {raw : List UInt8} {xs : Block}
    (receipt : Receipt pc raw xs) : Bounded pc xs :=
  receipt.closed.bounded

end Solver.EndToEnd.LinkedBlock
