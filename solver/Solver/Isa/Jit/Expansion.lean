import Solver.Isa.Jit.Effect

/-! Combine instruction tables on a common ISA state. Both sides must
agree on the register, PC and byte observations and on liveness. -/
namespace Solver.Isa.Jit.Backend
open Solver.Core

def union {P : Platform} {A B R : Type} [DecidableEq R]
    (a : Backend P A R) (b : Backend P B R)
    (same : a.observe = b.observe) (live : a.live = b.live) : Backend P (A ⊕ B) R where
  family := Sum.elim a.family b.family
  check := Sum.elim a.check b.check
  ready := Sum.elim a.ready b.ready
  live := a.live
  observe := a.observe
  execute := Sum.elim a.execute b.execute
  effect := Sum.elim a.effect b.effect
  correct := by
    intro op bytes s valid ready ok
    cases op with
    | inl k => exact a.correct k bytes s valid ready ok
    | inr k =>
      rw [live, same]
      rw [live] at ok
      exact b.correct k bytes s valid ready ok

end Solver.Isa.Jit.Backend
