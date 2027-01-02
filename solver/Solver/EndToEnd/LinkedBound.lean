import Solver.EndToEnd.LinkedGraph

/-! Entry bounds follow from the remaining budget of each checked state. -/
namespace Solver.EndToEnd.LinkedBlock
open Solver.Core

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

namespace Solver.EndToEnd.LinkedGraph
open Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock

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
