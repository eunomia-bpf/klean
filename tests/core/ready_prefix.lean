import Solver.Machine.Device.ReadyPrefix

open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.Machine.PolledOutput.ReadyPrefix

namespace ReadyPrefixTest

def narrow : Config := ⟨.mmio 0x1000 0x2000, 1⟩
def wider : Config := ⟨.mmio 0x1000 0x2000, 3⟩

theorem hle : ReadyLe narrow wider := by
  intro v h
  simp only [narrow, wider, Config.ready] at h ⊢
  have h2 : ∀ b : BitVec 8, (b &&& 1) != 0 → (b &&& 3) != 0 := by decide +kernel
  have h4 : (v.toBitVec &&& 1 != 0) = true := h
  exact h2 v.toBitVec h4

-- Wider mask accepts the `2` sample, so output strictly grows.
example : observe narrow 2 7 (trace narrow 2 7 [1, 2, 1] [10, 20, 30]) = [10, 20] ∧
    observe wider 2 7 (trace wider 2 7 [1, 2, 1] [10, 20, 30]) = [10, 20, 30] ∧
    (observe narrow 2 7 (trace narrow 2 7 [1, 2, 1] [10, 20, 30])) <+:
      observe wider 2 7 (trace wider 2 7 [1, 2, 1] [10, 20, 30]) := by decide

-- Narrow already drains payload: both saturate to the full payload.
example : observe narrow 2 7 (trace narrow 2 7 [1, 1, 1] [10, 20]) = [10, 20] ∧
    observe wider 2 7 (trace wider 2 7 [1, 1, 1] [10, 20]) = [10, 20] := by decide

-- Empty payload stays empty under both.
example : observe narrow 2 7 (trace narrow 2 7 [1, 3] ([] : List UInt8)) = [] ∧
    observe wider 2 7 (trace wider 2 7 [1, 3] ([] : List UInt8)) = [] := by decide

example (vs bs : List UInt8) :
    observe narrow 2 7 (trace narrow 2 7 vs bs) <+:
      observe wider 2 7 (trace wider 2 7 vs bs) :=
  observed_prefix (c₁ := narrow) (c₂ := wider) (i := 2) (d := 7) hle

example (vs bs : List UInt8) (hlt : vs.countP narrow.ready < vs.countP wider.ready)
    (notSat : vs.countP narrow.ready < bs.length) :
    (observe narrow 2 7 (trace narrow 2 7 vs bs)).length <
      (observe wider 2 7 (trace wider 2 7 vs bs)).length :=
  (observed_strict (c₁ := narrow) (c₂ := wider) (i := 2) (d := 7) hle hlt notSat).1

example (vs bs : List UInt8) (sat : bs.length ≤ vs.countP narrow.ready) :
    observe narrow 2 7 (trace narrow 2 7 vs bs) = bs ∧
    observe narrow 2 7 (trace narrow 2 7 vs bs) <+:
      observe wider 2 7 (trace wider 2 7 vs bs) :=
  observed_saturated_prefix (c₁ := narrow) (c₂ := wider) (i := 2) (d := 7) hle sat

end ReadyPrefixTest
