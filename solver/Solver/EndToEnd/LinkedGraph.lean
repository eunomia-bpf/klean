import Solver.Certificate.LinkedGraph
import Solver.EndToEnd.LinkedBlock

/-! Replay a conditional graph over the concrete bytes of its loaded image. -/
namespace Solver.EndToEnd.LinkedGraph
open Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock

open Solver.Machine.Image in
def Receipt (pc : Nat) (raw : List UInt8) (xs : Block) : Prop :=
  xs ≠ [] ∧ xs.flatten = raw.map UInt8.toBitVec ∧
  ∀ (p : Platform) (s : State p) (i : CpuId),
    let start := entry s i pc xs
    let g := layout (BitVec.ofNat 64 pc) xs
    ContractSatisfied (machine p i g true) start (contract p i g) ∧
    (∀ tr t, Steps (machine p i g true) start tr t →
      Steps (machine p i g false) start (mapTrace some tr) t) ∧
    ∀ file img, parse file false = some img →
      window img (fun _ => true) pc raw.length = some raw →
      ∀ before, X64.fetch (cpu start i) raw.length =
        (Solver.Machine.Image.fetch (load img before) pc raw.length).map UInt8.toBitVec

open Solver.Machine.Image in
/-- The per-state execution payload carried by a receipt. -/
theorem Receipt.payload {pc : Nat} {raw : List UInt8} {xs : Block}
    (receipt : Receipt pc raw xs) (p : Platform) (s : State p) (i : CpuId) :
    ContractSatisfied (machine p i (layout (BitVec.ofNat 64 pc) xs) true)
        (entry s i pc xs) (contract p i (layout (BitVec.ofNat 64 pc) xs)) ∧
    (∀ tr t, Steps (machine p i (layout (BitVec.ofNat 64 pc) xs) true)
        (entry s i pc xs) tr t →
      Steps (machine p i (layout (BitVec.ofNat 64 pc) xs) false)
        (entry s i pc xs) (mapTrace some tr) t) ∧
    ∀ file img, parse file false = some img →
      window img (fun _ => true) pc raw.length = some raw →
      ∀ before, X64.fetch (cpu (entry s i pc xs) i) raw.length =
        (Solver.Machine.Image.fetch (load img before) pc raw.length).map UInt8.toBitVec :=
  receipt.2.2 p s i

open Solver.Machine.Image in
theorem replay {pc : Nat} {raw : List UInt8} {xs : Block}
    (ok : accept pc xs = true) (bytes : xs.flatten = raw.map UInt8.toBitVec) :
    Receipt pc raw xs := by
  have ne : xs ≠ [] := by intro h; simp [accept, h] at ok
  have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  refine ⟨ne, bytes, ?_⟩
  intro p s i start g
  have good : Good g start i :=
    good_install s i _ ok (fetched (cpu s i).mem pc xs.flatten bound)
  exact ⟨verified good, fun _ _ path => ((rule p i g).replay good path).1,
    fun _ _ parsed w => entry_loaded bound bytes s i parsed w⟩

/-- Every execution from the entry retires at most `xs.length` instructions,
preserves memory, and can step while the range has not exited. -/
def Bounded (pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId) (tr : Trace) (t : State p),
    let g := layout (BitVec.ofNat 64 pc) xs
    Steps (machine p i g true) (entry s i pc xs) tr t →
    tr.length ≤ xs.length ∧ t.memory = (entry s i pc xs).memory ∧
    (code t i ≠ [] → ∃ l u, (machine p i g true).step t l u)

theorem Receipt.bounded {pc : Nat} {raw : List UInt8} {xs : Block}
    (receipt : Receipt pc raw xs)
    (up : forwardTable (layout (BitVec.ofNat 64 pc) xs) = true) : Bounded pc xs := by
  intro p s i tr t g path
  have ok : Good g (entry s i pc xs) i := (receipt.payload p s i).1.initPre
  obtain ⟨count, rest⟩ := ok.bounded up tr t path
  exact ⟨Nat.le_trans count (Nat.le_of_eq (layout_length ..)), rest⟩

end Solver.EndToEnd.LinkedGraph
