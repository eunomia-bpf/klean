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

/-- The order on one CPU is independent of interleaved remote entries. -/
def stack (a : Active) (c : CpuId) : List Nat :=
  a.filterMap fun (j,v) => if j = c then some v else none

theorem mem_stack {a : Active} {c v : Nat} : v ∈ stack a c ↔ (c,v) ∈ a := by
  simp [stack, List.mem_filterMap]

private theorem pop {a : Active} {c v : Nat}
    (top : a.find? (fun x => x.1 == c) = some (c,v)) (j : CpuId) :
    stack a j = if j = c then v :: stack (a.erase (c,v)) j else stack (a.erase (c,v)) j := by
  induction a with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨k,w⟩ := p
    by_cases eq : k = c
    · subst k
      simp at top
      subst w
      by_cases h : j = c
      · subst j; simp [stack]
      · simp [stack, h, Ne.symm h]
    · simp [eq] at top
      rw [List.erase_cons_tail (by simp [eq])]
      have tail := ih top
      unfold stack at *
      by_cases h : j = c
      · subst j
        simp [eq] at tail ⊢
        exact tail
      · simp [h] at tail ⊢
        simp [List.filterMap_cons, tail]

/-- Recover the top frame as well as suspended frames. Membership alone
would let a nested handler issue writes for its interrupted caller. -/
theorem stack_step {P : Platform} {ports : Ports P} {M : MachineSemantics (platform P)}
    {s t : MachineState (platform P)} {l : Label} {a b : Active}
    (frame : Frame ports M) (step : M.step s l t)
    (before : ∀ j, s.irq.inService j = stack a j) (ok : update a l = some b) :
    ∀ j, t.irq.inService j = stack b j := by
  intro j
  rcases frame _ _ _ step with ⟨u, irq, same⟩ | ⟨_, same, _, other⟩
  · rw [same]
    cases irq with
    | raise => cases ok; exact before j
    | @deliverIRQ c d v hd =>
      cases ok
      by_cases h : j = c
      · subst j
        simp [deliver, switch, before, stack]
      · simp [deliver, switch, before, stack, h, Ne.symm h]
    | returnIRQ c v rest _ top =>
      simp only [update] at ok
      split at ok <;> cases ok
      rename_i found
      have h := before j
      rw [pop found j] at h
      by_cases eq : j = c
      · subst j
        simpa [switch, top] using h
      · simpa [switch, eq] using h
  · have skip : update a l = some a := by
      cases l with
      | tau => rfl
      | vis e => cases e <;> first | rfl | exact (other _ rfl rfl).elim
    rw [skip] at ok
    cases ok
    rw [same, before]

/-- All CPUs have left their handlers at the cut. This says nothing
about pending requests, masking, or delivery after the cut. -/
theorem check_sound {M : MachineSemantics (platform P)} {tr : Trace}
    (proj : Frame ports M) (run : Steps M s tr t)
    (initial : ∀ c, s.irq.inService c = []) (ok : check tr = true) :
    ∀ c, t.irq.inService c = [] := by
  have aux (a : Active) (stacks : ∀ j, s.irq.inService j = stack a j)
      (done : tr.foldlM update a = some []) : ∀ j, t.irq.inService j = [] := by
    clear initial ok
    induction run generalizing a with
    | refl => cases done; exact stacks
    | @step x y _ l _ first _ ih =>
      cases he : update a l with
      | none => simp [List.foldlM_cons, he] at done
      | some b =>
        exact ih b (stack_step proj first stacks he) (by simpa [List.foldlM_cons, he] using done)
  exact aux [] initial (beq_iff_eq.mp ok)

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

end Solver.Machine.Interrupt.Service
