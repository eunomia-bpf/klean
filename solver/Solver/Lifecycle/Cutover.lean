import Solver.Lifecycle.Machine
import Solver.Machine.Memory.Region

namespace Klean.Lifecycle.Cutover
open Solver.Core Solver.Machine

/-- Retain the acknowledgements in order with every CPU's stores, updates,
fences, deliveries and returns. A raise alone cannot suspend a CPU. -/
def relevant (name : String) (l : Label) : Bool :=
  match l with
  | .vis (.externalReturn _ sym) => sym == name
  | _ => Memory.Region.relevant l

def ack (name : String) (c : CpuId) : Label := .vis (.externalReturn c name)

/-- Check the first acknowledgement on each CPU. A later drain cannot
justify an early switch, even if the final queues are empty. -/
def check (m : Memory.MemoryModel) (name : String) (cpus : List CpuId) (tr : Trace) : Bool :=
  !cpus.isEmpty && cpus.all fun c =>
    let pre := tr.takeWhile (· != ack name c)
    tr.contains (ack name c) &&
      pre.foldlM (Interrupt.track c) [] == some [] &&
      Memory.Region.localDrain m c pre

variable {P : Platform} {m : Memory.MemoryModel} {N : Nat}
abbrev System (P : Platform) (m : Memory.MemoryModel) := Memory.platform (Interrupt.platform P) m

/-- Recover the actual step at the first marker, including all silent
and unrelated hardware steps omitted from the replay. -/
private theorem first_marker {M : MachineSemantics P} {s t tr}
    {keep : Label → Bool} {mark : Label} (run : Steps M s tr t)
    (found : mark ∈ tr.filter keep) :
    ∃ pre u v post, Steps M s pre u ∧ M.step u mark v ∧ Steps M v post t ∧
      (tr.filter keep).takeWhile (· != mark) = pre.filter keep := by
  induction run with
  | refl => simp at found
  | @step x y z l ls step rest ih =>
    by_cases kept : keep l = true
    · by_cases hit : l = mark
      · subst l
        exact ⟨[], x, y, ls, .refl _, step, rest, by simp [kept]⟩
      obtain ⟨pre, u, v, post, prior, atMark, later, eq⟩ :=
        ih (by simpa [kept, Ne.symm hit] using found)
      exact ⟨l :: pre, u, v, post, .step step prior, atMark, later, by simp [kept, hit, eq]⟩
    · obtain ⟨pre, u, v, post, prior, atMark, later, eq⟩ :=
        ih (by simpa [kept] using found)
      exact ⟨l :: pre, u, v, post, .step step prior, atMark, later, by simp [kept, eq]⟩

variable {M : MachineSemantics (System P m)} {name : String} {cpus : List CpuId}
  {active : MachineState (System P m) → CpuId → Bool}

/-- The implementation must establish the meaning and persistence of the
version bit. The controller and queue conditions at the switch are proved
from the trace, never assumed of all external returns. -/
structure Implementation (M : MachineSemantics (System P m))
    (ports : Interrupt.Ports (Memory.platform P m)) (a : Accounting (System P m) N)
    (active : MachineState (System P m) → CpuId → Bool) (name : String) : Prop where
  protocol : Link M a
  service : Interrupt.Frame ports M
  queues : Memory.QueueProjection (P := Interrupt.platform P) (m := m) M
  switch : ∀ s c t, M.step s (ack name c) t → s.irq.inService c = [] →
    s.memorySys.stores c = [] → s.memorySys.dirty c = [] → active t c = true
  persist : ∀ s l t, M.step s l t → ∀ c, active s c = true → active t c = true

theorem check_sound {ports : Interrupt.Ports (Memory.platform P m)}
    {a : Accounting (System P m) N} {script : Trace} {s t tr}
    (impl : Implementation M ports a active name)
    (checked : check m name cpus script = true)
    (run : Steps M s tr t) (binding : tr.filter (relevant name) = script)
    (idle : ∀ c ∈ cpus, s.irq.inService c = [])
    (inactive : m ≠ .device → ∀ c ∈ cpus, s.memorySys.dirty c = []) :
    ∀ c ∈ cpus, active t c = true := by
  subst script
  intro c member
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 c member
  simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at ok
  obtain ⟨⟨found, balanced⟩, clean⟩ := ok
  obtain ⟨pre, u, v, post, prior, atMark, later, eq⟩ := first_marker run found
  rw [eq] at balanced clean
  have normal := Interrupt.Service.normal_of_filter impl.service prior
    (idle c member) (fun _ => rfl) (fun _ => rfl) balanced
  have keep (l : Label) (hit : Memory.Region.relevant l = true) : relevant name l = true := by
    cases l with
    | tau => contradiction
    | vis e => cases e <;> first | rfl | contradiction
  obtain ⟨stores, dirty⟩ := Memory.Region.localDrain_sound impl.queues prior keep clean
    (fun off => inactive off c member)
  exact Steps.invariant_induction (Inv := fun z => active z c = true)
    (fun x l y h step => impl.persist x l y step c h) later
    (impl.switch u c v atMark normal stores dirty)

end Klean.Lifecycle.Cutover
