import Solver.Machine.Memory
import Solver.Machine.Interrupt.Service

namespace Solver.Machine.Memory
open Solver.Core

structure Region where
  base : PhysAddr
  size : Nat

namespace Region

def contains (r : Region) (x : PhysAddr) : Bool :=
  r.base ≤ x && x.toNat < r.base.toNat + r.size

/-- Preserve all potentially draining operations, including those at
unrelated addresses. A locked update elsewhere can empty a CPU FIFO. -/
def relevant : Label → Bool
  | .vis (.memWrite ..) | .vis (.atomicRMW ..) | .vis (.fence ..)
  | .vis (.irqDeliver ..) | .vis (.irqReturn ..) => true
  | _ => false

/-- Use the existing byte transfer once per label. For an in-range
write, select its own address so it always registers as a hit. -/
def advance (r : Region) (m : MemoryModel) (p : List CpuId) (l : Label) : List CpuId :=
  let x := match l with
    | .vis (.memWrite _ _ a _ _ _) | .vis (.atomicRMW _ a _ _ _ _) =>
      if r.contains a then a else r.base
    | _ => r.base
  outstanding m x p l

def check (r : Region) (m : MemoryModel) (tr : Trace) : Bool :=
  0 < r.size && r.base.toNat + r.size ≤ 2^64 &&
    (tr.foldl (advance r m) []).isEmpty && Interrupt.Service.check tr

variable {r : Region} {m : MemoryModel} {tr : Trace} {x : PhysAddr}

theorem advance_sound (inside : r.contains x = true) {p q : List CpuId} (sub : p ⊆ q)
    (l : Label) : outstanding m x p l ⊆ if relevant l then advance r m q l else q := by
  cases l with
  | tau => exact sub
  | vis e =>
    cases e <;> try exact sub
    case fence c o =>
      cases o <;> simp [advance, outstanding, relevant, List.subset_def] at sub ⊢ <;> grind
    all_goals
      simp only [advance, relevant, ↓reduceIte]
      unfold outstanding
      split <;> simp [List.subset_def] at sub ⊢ <;> grind

theorem fold_subset (inside : r.contains x = true) {p q : List CpuId} (sub : p ⊆ q) :
    tr.foldl (outstanding m x) p ⊆ (tr.filter relevant).foldl (advance r m) q := by
  induction tr generalizing p q with
  | nil => exact sub
  | cons l ls ih =>
    have next := advance_sound (m := m) inside sub l
    cases h : relevant l <;> simp [h] at next ⊢ <;> exact ih next

/-- Start with a possible backlog on this CPU. Replay the whole physical
range symbolically, retaining the effects of strong stores and updates.
Other CPUs may still have outstanding stores at a local checkpoint. -/
def localDrain (m : MemoryModel) (c : CpuId) (events : Trace) : Bool :=
  decide (c ∉ (events.filter relevant).foldl (advance ⟨0, UInt64.size⟩ m) [c])

theorem localDrain_sound {P : Platform}
    {M : MachineSemantics (platform P m)} {s t : State P m} {c : CpuId} {keep : Label → Bool}
    (frame : QueueProjection (P := P) (m := m) M) (run : Steps M s tr t)
    (retain : ∀ l, relevant l = true → keep l = true)
    (clean : localDrain m c (tr.filter keep) = true)
    (inactive : m ≠ .device → s.memorySys.dirty c = []) :
    t.memorySys.stores c = [] ∧ t.memorySys.dirty c = [] := by
  have eq : (tr.filter keep).filter relevant = tr.filter relevant := by
    rw [List.filter_filter]
    congr 1
    funext l
    cases h : relevant l <;> simp [*]
  simp only [localDrain, eq, decide_eq_true_eq] at clean
  have absent (a : PhysAddr) :
      (∀ b, (a,b) ∉ t.memorySys.stores c) ∧ a ∉ t.memorySys.dirty c := by
    have h : QueueBound m s.memorySys c a [c] := by
      refine ⟨by simp, ?_⟩
      rintro (bad | off)
      · simp at bad
      · simp [inactive off]
    have bound := projected_bound frame run h
    have inside : contains ⟨0, UInt64.size⟩ a = true := by simp [contains, UInt64.toNat_lt_size]
    have done : c ∉ tr.foldl (outstanding m a) [c] :=
      fun hit => clean (fold_subset inside (List.Subset.refl _) hit)
    exact ⟨bound.1 done, bound.2 (.inl done)⟩
  exact ⟨List.eq_nil_iff_forall_not_mem.mpr fun w => (absent w.1).1 w.2,
    List.eq_nil_iff_forall_not_mem.mpr fun a => (absent a).2⟩

/-- One pass suffices for arbitrarily many bytes. The trace may omit
loads, silent propagation, raises and device events. -/
theorem check_sound (ok : r.check m (tr.filter relevant) = true) :
    Interrupt.Service.check tr = true ∧
      ∀ a, r.contains a = true → checkDrained m a tr = true := by
  simp only [check, Bool.and_eq_true, List.isEmpty_iff] at ok
  constructor
  · have same (a : Interrupt.Service.Active) :
        (tr.filter relevant).foldlM Interrupt.Service.update a =
        tr.foldlM Interrupt.Service.update a := by
      clear ok
      induction tr generalizing a with
      | nil => rfl
      | cons l ls ih =>
        by_cases h : relevant l = true
        · simp [h, List.foldlM_cons, ih]
        have eq : Interrupt.Service.update a l = some a := by
          cases l with
          | tau => rfl
          | vis e => cases e <;> first | rfl | contradiction
        simp [h, List.foldlM_cons, eq, ih]
    unfold Interrupt.Service.check at *
    rw [← same]
    exact ok.2
  · intro a inside
    have bound := fold_subset (m := m) (tr := tr) inside (p := []) (q := []) (by simp)
    rw [ok.1.2] at bound
    exact List.isEmpty_iff.mpr (List.subset_nil.mp bound)

/-- Submissions expose an address but no transaction ID. Completions
expose an ID but no address. Retain a possible pin until the issuing
device drains, even when a different transfer could have finished. -/
structure Pins where
  active : List DeviceId
  marked : List DeviceId

def Pins.submit (p : Pins) (r : Region) (d : DeviceId) (a : PhysAddr) : Pins :=
  ⟨d :: p.active, if r.contains a then p.marked.insert d else p.marked⟩

def Pins.update (r : Region) (p : Pins) : Label → Option Pins
  | .vis (.dmaRead d _ a 1) | .vis (.dmaWrite d _ a 1) => some (p.submit r d a)
  | .vis (.dmaRead ..) | .vis (.dmaWrite ..) => none
  | .vis (.dmaCompletion d _) => do
    guard (d ∈ p.active)
    let rest := p.active.erase d
    return ⟨rest, if d ∈ rest then p.marked else p.marked.filter (· != d)⟩
  | _ => some p

def Pins.Covers (p : Pins) (r : Region) (xs : List Transfer) : Prop :=
  p.active.Perm (xs.map Transfer.dev) ∧
    ∀ tx ∈ xs, r.contains tx.pa = true → tx.dev ∈ p.marked

theorem Pins.update_sound {p q : Pins} {xs ys l} (step : TransferStep xs l ys)
    (cov : p.Covers r xs) (ok : update r p l = some q) : q.Covers r ys := by
  obtain ⟨perm, marked⟩ := cov
  cases step with
  | submit tx =>
    have eq : p.submit r tx.dev tx.pa = q := by
      unfold DMA.transferEvent at ok
      split at ok <;> exact Option.some.inj ok
    subst q
    refine ⟨List.Perm.cons _ perm, ?_⟩
    intro y mem hit
    rcases List.mem_cons.mp mem with rfl | prev
    · simp [submit, hit]
    · have := marked y prev hit
      unfold submit
      split <;> simp_all
  | complete tx mem =>
    have present : tx.dev ∈ p.active := perm.mem_iff.mpr (List.mem_map_of_mem mem)
    simp [update, guard, present] at ok
    subst q
    have remaining : (p.active.erase tx.dev).Perm ((xs.erase tx).map Transfer.dev) := by
      have reorder := perm.trans ((List.perm_cons_erase mem).map Transfer.dev)
      exact (List.perm_cons_erase present).symm.trans reorder |>.cons_inv
    refine ⟨remaining, ?_⟩
    intro y hy hit
    have keep := marked y (List.mem_of_mem_erase hy) hit
    have live := remaining.mem_iff.mpr (List.mem_map_of_mem hy)
    by_cases eq : y.dev = tx.dev
    · rw [eq] at live
      simp [live, keep]
    · split <;> simp [keep, eq]
  | frame other =>
    have same : update r p l = some p := by
      cases l with
      | tau => rfl
      | vis e =>
        cases e <;> try rfl
        case dmaRead d _ _ _ | dmaWrite d _ _ _ | dmaCompletion d _ =>
          specialize other d
          simp [DMA.submitted, DMA.completed] at other
    rw [same] at ok
    cases ok
    exact ⟨perm, marked⟩

/-- One projected prefix includes every potential pin, delivery, return,
raise and queue transition. Silent propagation need not be recorded. -/
def observed (l : Label) : Bool :=
  relevant l || match l with
  | .vis (.irqRaise ..) | .vis (.dmaRead ..) | .vis (.dmaWrite ..)
  | .vis (.dmaCompletion ..) => true
  | _ => false

def unpinned (r : Region) (script : Trace) : Bool :=
  match script.foldlM (Pins.update r) ⟨[], []⟩ with
  | some ⟨_, []⟩ => true
  | _ => false

theorem unpinned_sound {P : Platform} {M : MachineSemantics P}
    {pending : MachineState P → List Transfer} {s t : MachineState P}
    (frame : TransferFrame M pending) (run : Steps M s tr t)
    (initial : pending s = []) (ok : unpinned r (tr.filter observed) = true) :
    ∀ tx ∈ pending t, r.contains tx.pa = false := by
  have aux (p q : Pins) (cov : p.Covers r (pending s))
      (checked : (tr.filter observed).foldlM (Pins.update r) p = some q) :
      q.Covers r (pending t) := by
    clear initial ok
    induction run generalizing p with
    | refl => cases checked; exact cov
    | @step x y _ l _ step _ ih =>
      by_cases keep : observed l = true
      · cases hu : Pins.update r p l with
        | none => simp [keep, List.foldlM_cons, hu] at checked
        | some b =>
          exact ih b (Pins.update_sound (frame _ _ _ step) cov hu)
            (by simpa [keep, List.foldlM_cons, hu] using checked)
      · have skip : Pins.update r p l = some p := by
          cases l with
          | tau => rfl
          | vis e => cases e <;> first | rfl | exact (keep rfl).elim
        exact ih p (Pins.update_sound (frame _ _ _ step) cov skip)
          (by simpa [keep] using checked)
  unfold unpinned at ok
  split at ok
  · rename_i _ done
    have pin := (aux ⟨[], []⟩ _ (by simp [Pins.Covers, initial]) done).2
    simpa using pin
  · contradiction

end Region
end Solver.Machine.Memory
