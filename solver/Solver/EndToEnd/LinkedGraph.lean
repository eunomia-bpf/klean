import Solver.Certificate.LinkedGraph
import Solver.EndToEnd.LinkedBlock

/-! Replay a conditional graph over the concrete bytes of its loaded image. -/
namespace Solver.EndToEnd.LinkedGraph
open Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock

/-- A graph receipt carries the shared entry payload and the graph execution
clauses; its loader clause is the one in `Entry`, with `entry` unfolding to
the same start state used here. -/
def Receipt (pc : Nat) (raw : List UInt8) (xs : Block) : Prop :=
  Entry pc raw xs ∧
  ∀ (p : Platform) (s : State p) (i : CpuId),
    let start := entry s i pc xs
    let g := layout (BitVec.ofNat 64 pc) xs
    ContractSatisfied (machine p i g true) start (contract p i g) ∧
    (∀ tr t, Steps (machine p i g true) start tr t →
      Steps (machine p i g false) start (mapTrace some tr) t)

open Solver.Machine.Image in
theorem replay {pc : Nat} {raw : List UInt8} {xs : Block}
    (ok : accept pc xs = true) (bytes : xs.flatten = raw.map UInt8.toBitVec) :
    Receipt pc raw xs := by
  have ne : xs ≠ [] := by intro h; simp [accept, h] at ok
  have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  refine ⟨⟨ne, bytes, fun _ _ parsed w before _ s i =>
    entry_loaded bound bytes s i parsed w before⟩, ?_⟩
  intro p s i start g
  have good : Good g start i :=
    good_install s i _ ok (fetched (cpu s i).mem pc xs.flatten bound)
  exact ⟨verified good, fun _ _ path => ((rule p i g).replay good path).1⟩

end Solver.EndToEnd.LinkedGraph
