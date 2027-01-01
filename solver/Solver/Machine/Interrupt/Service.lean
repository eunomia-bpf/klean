import Solver.Machine.Interrupt

namespace Solver.Machine.Interrupt.Service
open Solver.Core

/-- Interleaved stacks, newest delivery first. A pending request has no
suspended continuation until the controller delivers it. -/
abbrev Active := List (CpuId × Nat)

def update (active : Active) : Label → Option Active
  | .vis (.irqDeliver c v) => some ((c,v) :: active)
  | .vis (.irqReturn c v) =>
    if active.find? (fun x => x.1 == c) = some (c,v) then some (active.erase (c,v)) else none
  | _ => some active

def check (tr : Trace) : Bool := tr.foldlM update [] == some []

def Covers (q : Controller) (active : Active) : Prop :=
  ∀ c v, v ∈ q.inService c → (c,v) ∈ active

variable {P : Platform} {ports : Ports P} {s t : MachineState (platform P)}

theorem update_sound {l : Label} {a b : Active} (h : Step ports s l t)
    (ordered : Nested s.irq) (before : Covers s.irq a) (ok : update a l = some b) :
    Covers t.irq b := by
  intro j w hw
  cases h with
  | raise =>
    cases ok
    exact before j w hw
  | @deliverIRQ c d v hd =>
    cases ok
    by_cases eq : j = c
    · subst j
      simp only [deliver, switch, ↓reduceIte, List.mem_cons] at hw
      rcases hw with rfl | prev
      · exact .head ..
      · exact .tail _ (before c w prev)
    · exact .tail _ (before j w (by simpa [deliver, switch, eq] using hw))
  | returnIRQ c v rest _ top =>
    simp only [update] at ok
    split at ok <;> cases ok
    by_cases eq : j = c
    · subst j
      have mem : w ∈ rest := by simpa [switch] using hw
      have ord := ordered c
      rw [top] at ord
      have ne : w ≠ v := fun e =>
        Nat.ne_of_lt ((List.pairwise_cons.mp ord).1 w mem) (congrArg s.irq.priority e)
      exact (List.mem_erase_of_ne (by simp [ne])).mpr (before c w (by simp [top, mem]))
    · exact (List.mem_erase_of_ne (by simp [eq])).mpr
        (before j w (by simpa [switch, eq] using hw))

/-- A remote return, even on the same vector, cannot release this
CPU's frame. Nor can a nested return with a different vector. -/
theorem keep_active {a b : Active} {l : Label} {c v : Nat}
    (present : (c,v) ∈ a) (step : update a l = some b)
    (other : l ≠ .vis (.irqReturn c v)) : (c,v) ∈ b := by
  unfold update at step
  split at step
  · cases step
    exact .tail _ present
  · rename_i j w
    have ne : (c,v) ≠ (j,w) := by grind
    split at step <;> cases step
    exact (List.mem_erase_of_ne ne).mpr present
  · cases step
    exact present

theorem in_service_until {M : MachineSemantics (platform P)} {tr : Trace} {c v : Nat}
    (frame : Frame ports M) (run : Steps M s tr t) (present : v ∈ s.irq.inService c)
    (openFrame : .vis (.irqReturn c v) ∉ tr) : v ∈ t.irq.inService c := by
  induction run with
  | refl => exact present
  | @step x y _ l _ step _ ih =>
    simp only [List.mem_cons, not_or] at openFrame
    apply ih _ openFrame.2
    rcases frame x l y step with ⟨u, irq, same⟩ | ⟨_, same, _⟩
    · rw [same]
      cases irq with
      | raise => exact present
      | @deliverIRQ j _ _ _ =>
        by_cases h : c = j
        · subst j
          simp [deliver, switch, present]
        · simpa [deliver, switch, h] using present
      | returnIRQ j w _ _ top =>
        by_cases h : c = j
        · subst j
          simp [top] at present
          simpa [switch] using present.resolve_left (fun eq => openFrame.1 (by rw [eq]))
        · simpa [switch, h] using present
    · rwa [same]

/-- All CPUs have left their handlers at the cut. This says nothing
about pending requests, masking, or delivery after the cut. -/
theorem check_sound {M : MachineSemantics (platform P)} {tr : Trace}
    (proj : Frame ports M) (run : Steps M s tr t)
    (initial : ∀ c, s.irq.inService c = []) (ok : check tr = true) :
    ∀ c, t.irq.inService c = [] := by
  have aux (a : Active) (ord : Nested s.irq) (cov : Covers s.irq a)
      (done : tr.foldlM update a = some []) : Covers t.irq [] := by
    clear initial ok
    induction run generalizing a with
    | refl => cases done; exact cov
    | @step x y _ l _ first _ ih =>
      rw [List.foldlM_cons] at done
      cases he : update a l with
      | none => simp [he] at done
      | some b =>
        rw [he] at done
        rcases proj x l y first with ⟨u, h, same⟩ | ⟨_, st, pr, other⟩
        · exact ih b (same.symm ▸ nested_step h ord)
            (same.symm ▸ update_sound h ord cov he) done
        · have skip : update a l = some a := by
            cases l with
            | tau => rfl
            | vis e =>
              have ne := other e rfl
              cases e <;> first | rfl | exact (ne rfl).elim
          rw [skip] at he
          cases he
          exact ih a (by unfold Nested; rw [st, pr]; exact ord)
            (by unfold Covers; rw [st]; exact cov) done
  have last := aux [] (by simp [Nested, initial]) (by simp [Covers, initial]) (beq_iff_eq.mp ok)
  intro c
  exact List.eq_nil_iff_forall_not_mem.mpr fun w hw => List.not_mem_nil (last c w hw)

/-- Stack balance alone does not exclude a raise during service. Replay
all selected vectors against the same prefix, including coalesced raises.
The projection may omit only events irrelevant to the selected signals. -/
theorem quiet_vectors {M : MachineSemantics (platform P)} {tr : Trace}
    {keep : Label → Bool} {vectors : List Nat}
    (frame : Frame ports M) (run : Steps M s tr t)
    (idle : ∀ c, s.irq.inService c = [])
    (quiet : ∀ v ∈ vectors, ∀ d, s.irq.pending d v = false)
    (complete : ∀ v ∈ vectors, ∀ l, keep l = false → signal v l = none)
    (ok : vectors.all (fun v => checkQuiet v (tr.filter keep)) = true) :
    ∀ v ∈ vectors, Quiescent t.irq v := by
  intro v hv
  apply checkQuiet_sound frame run (by simp [Nested, idle]) ⟨quiet v hv, by simp [idle]⟩
  have checked := List.all_eq_true.mp ok v hv
  have eq : (tr.filter keep).filterMap (signal v) = tr.filterMap (signal v) := by
    rw [List.filterMap_filter]
    congr 1
    funext l
    cases h : keep l
    · simp [complete v hv l h]
    · rfl
  rwa [checkQuiet, eq] at checked

/-- A local checkpoint need only retain this CPU's entries and returns.
A pending source does not suspend a continuation. Other CPUs may still
be inside handlers when this CPU reaches the checkpoint. -/
theorem normal_of_filter {M : MachineSemantics (platform P)} {tr : Trace}
    {c : CpuId} {keep : Label → Bool}
    (frame : Frame ports M) (run : Steps M s tr t) (normal : s.irq.inService c = [])
    (entries : ∀ v, keep (.vis (.irqDeliver c v)) = true)
    (returns : ∀ v, keep (.vis (.irqReturn c v)) = true)
    (ok : (tr.filter keep).foldlM (track c) [] = some []) :
    t.irq.inService c = [] := by
  have same (stack : List Nat) :
      (tr.filter keep).foldlM (track c) stack = tr.foldlM (track c) stack := by
    clear ok run
    induction tr generalizing stack with
    | nil => rfl
    | cons l tr ih =>
      by_cases h : keep l = true
      · simp [h, List.foldlM_cons, ih]
      have skip : track c stack l = some stack := by
        cases l with
        | tau => rfl
        | vis e =>
          cases e <;> try rfl
          case irqDeliver j v =>
            by_cases eq : j = c
            · exact (h (eq.symm ▸ entries v)).elim
            simp [track, eq]
          case irqReturn j v =>
            by_cases eq : j = c
            · exact (h (eq.symm ▸ returns v)).elim
            simp [track, eq]
      simp [h, skip, List.foldlM_cons, ih]
  rw [same] at ok
  exact (frame.balanced run ok).trans normal

end Solver.Machine.Interrupt.Service
