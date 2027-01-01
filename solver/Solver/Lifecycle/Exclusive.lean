import Solver.Lifecycle.Region
import Solver.Machine.Memory.Exclusive

namespace Klean.Lifecycle.Exclusive
open Solver.Core Solver.Machine Memory.Exclusive Reception

variable {P : Platform} {m : Memory.MemoryModel} {N : Nat}
  {M : MachineSemantics (System P m)} {ports : Interrupt.Ports (Memory.platform P m)}
  {a : Accounting (System P m) N} {pending : MachineState (System P m) → List Transfer}
  {r : Memory.Region} {vs vectors : List Nat} {script : Trace}

open Memory.Snapshot in
theorem at_step (impl : Implementation M ports a pending) (dma : Memory.TransferFrame M pending)
    {s t tr l rest} (run : Steps M s tr t) {q : Cursor}
    (bound : Bound r q s (pending s)) (stacks : ∀ j, s.irq.inService j = Interrupt.Service.stack q.active j)
    (ok : Memory.Exclusive.scan r m vs q ((tr ++ l :: rest).filter Memory.Region.observed) = true) :
    Protected r vs t (pending t) l := by
  induction run generalizing q with
  | refl =>
    obtain ⟨good, allowed, _⟩ := Memory.Exclusive.uncons ok
    exact protected_step bound stacks good allowed
  | step first _ ih =>
    obtain ⟨_, _, active, pins, irq, moved, tail⟩ := Memory.Exclusive.uncons ok
    exact ih (advance_bound impl.memory.queues dma first bound (a := active) moved)
      (Interrupt.Service.stack_step impl.irq first stacks irq) tail

/-- Every cut in the execution through free satisfies the write policy.
The same generation accounts for each write and the retirement suffix. -/
def Verified (M : MachineSemantics (System P m)) (a : Accounting (System P m) N)
    (pending : MachineState (System P m) → List Transfer)
    (r : Memory.Region) (vectors vs : List Nat) (script : Trace) : Prop :=
  ∀ {start s t stop prior l rest}, a.project start = init N → (∀ c, start.irq.inService c = []) →
    (∀ v ∈ vectors, ∀ d, start.irq.pending d v = false) → pending start = [] →
    Steps M start prior s → M.step s l t → Steps M t rest stop →
    (prior ++ l :: rest).filter Memory.Region.observed = script →
    ∀ (i : Fin N), a.slot stop i = .freed → (∀ x, r.contains x = true → a.overlaps i x 1) →
    (∀ x, r.contains x = true → Memory.DrainedAt start.memorySys x) →
    Protected r vs s (pending s) l ∧
    (∀ j, writer r l = some j → a.slot s i ≠ .freed) ∧
    Reclamation.Safe M a pending r vectors stop i

theorem sound (checked : check r m vs script = true)
    (retire : Reclamation.Verified M a pending r vectors script)
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (implementation : AllAssumptionsHold residual →
      Implementation M ports a pending ∧ Memory.TransferFrame M pending) :
    Verified M a pending r vectors vs script := by
  intro start s t stop prior l rest initial idle quiet empty run step later binding i dead inside clean
  obtain ⟨impl, dma⟩ := implementation holds
  have safe := retire initial idle quiet empty (run.trans (.step step later)) binding i dead inside clean
  subst script
  have base : Memory.Snapshot.Bound r Memory.Snapshot.initial start (pending start) := by
    refine ⟨by simp [Memory.Snapshot.initial, Memory.Region.Pins.Covers, empty], ?_⟩
    intro x hit j
    exact ⟨fun _ => (clean x hit j).1, fun _ => (clean x hit j).2⟩
  refine ⟨at_step impl dma run base idle (Bool.and_eq_true_iff.mp checked).2, ?_, safe⟩
  intro j write
  apply no_uaf (protocol_reachable a impl.link initial s ⟨_, run⟩)
  apply impl.link.covered _ _ _ step
  rcases impl.memory _ _ _ step with ⟨u, mem, _⟩ | ⟨_, other, _⟩
  · cases mem <;> simp [writer] at write
    all_goals exact inside _ write.1
  · unfold writer at write
    split at write <;> first | contradiction | exact (other _ rfl rfl).elim

end Klean.Lifecycle.Exclusive
