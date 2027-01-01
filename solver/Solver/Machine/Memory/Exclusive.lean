import Solver.Machine.Memory.Snapshot

namespace Solver.Machine.Memory.Exclusive
open Solver.Core Interrupt.Service Snapshot

/-- One group shares a physical region. An unselected interrupt may
suspend its owner, but cannot borrow the owner's write permission. -/
def owners (vs : List Nat) (q : Cursor) : Active :=
  q.active.filter fun p => vs.contains p.2

def valid (vs : List Nat) (q : Cursor) : Bool :=
  match owners vs q with
  | [] => true
  | [_] => q.pins.marked.isEmpty
  | _ => false

def boundary (vs : List Nat) : Label → Bool
  | .vis (.irqDeliver _ v) | .vis (.irqReturn _ v) => vs.contains v
  | _ => false

def writer (r : Region) : Label → Option CpuId
  | .vis (.memWrite c _ a _ _ _) | .vis (.atomicRMW c a _ _ _ _) =>
    if r.contains a then some c else none
  | _ => none

def permits (r : Region) (vs : List Nat) (q : Cursor) (l : Label) : Bool :=
  (!boundary vs l || (q.dirty.isEmpty && q.pins.marked.isEmpty)) &&
    match writer r l with
    | none => true
    | some j => (owners vs q).all fun (c,v) => j == c && (stack q.active c).head? == some v

def scan (r : Region) (m : MemoryModel) (vs : List Nat) (q : Cursor) : Trace → Bool
  | [] => valid vs q
  | l :: tr =>
    valid vs q && permits r vs q l &&
      match update q.active l, Region.Pins.update r q.pins l with
      | some a, some p => scan r m vs (move r m q l a p) tr
      | _, _ => false

def check (r : Region) (m : MemoryModel) (vs : List Nat) (script : Trace) : Bool :=
  vs.all (fun v => script.any fun l => match l with
    | .vis (.irqDeliver _ w) => w == v
    | _ => false) && scan r m vs initial script

variable {r : Region} {m : MemoryModel} {vs : List Nat} {q : Cursor} {l : Label} {tr : Trace}

theorem current (ok : scan r m vs q tr = true) : valid vs q = true := by
  cases tr with
  | nil => exact ok
  | cons => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

/-- Omitted labels preserve the entire cursor. In particular an unseen
load or propagation cannot release a writer or clear an obligation. -/
theorem uncons (ok : scan r m vs q ((l :: tr).filter Region.observed) = true) :
    valid vs q = true ∧ permits r vs q l = true ∧
    ∃ a p, update q.active l = some a ∧ Region.Pins.update r q.pins l = some p ∧
      scan r m vs (move r m q l a p) (tr.filter Region.observed) = true := by
  by_cases keep : Region.observed l = true
  · simp only [List.filter_cons, keep, ↓reduceIte, scan, Bool.and_eq_true] at ok
    refine ⟨ok.1.1, ok.1.2, ?_⟩
    have rest := ok.2
    split at rest <;> try contradiction
    exact ⟨_, _, by assumption, by assumption, rest⟩
  · simp only [List.filter_cons, ite_eq_right keep] at ok
    have skip : update q.active l = some q.active ∧
        Region.Pins.update r q.pins l = some q.pins ∧ Region.relevant l = false ∧
        permits r vs q l = true := by
      cases l with
      | tau => exact ⟨rfl, rfl, rfl, rfl⟩
      | vis e => cases e <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact (keep rfl).elim
    exact ⟨current ok, skip.2.2.2, _, _, skip.1, skip.2.1, by simpa [move, skip.2.2.1] using ok⟩

variable {P : Platform} {s : State (Interrupt.platform P) m} {xs : List Transfer}

def Protected (r : Region) (vs : List Nat) (s : State (Interrupt.platform P) m)
    (xs : List Transfer) (l : Label) : Prop :=
  (boundary vs l = true →
    (∀ x, r.contains x = true → DrainedAt s.memorySys x) ∧
    (∀ tx ∈ xs, r.contains tx.pa = false)) ∧
  ∀ c v, v ∈ vs → v ∈ s.irq.inService c →
    (∀ j w, w ∈ vs → w ∈ s.irq.inService j → (j,w) = (c,v)) ∧
    (∀ tx ∈ xs, r.contains tx.pa = false) ∧
    ∀ j, writer r l = some j → j = c ∧ (s.irq.inService j).head? = some v

theorem protected_step (bound : Bound r q s xs)
    (stacks : ∀ j, s.irq.inService j = stack q.active j)
    (good : valid vs q = true) (allowed : permits r vs q l = true) :
    Protected r vs s xs l := by
  obtain ⟨drain, write⟩ := Bool.and_eq_true_iff.mp allowed
  have away (clear : q.pins.marked = []) : ∀ tx ∈ xs, r.contains tx.pa = false := by
    intro tx h
    apply Bool.eq_false_iff.mpr
    intro hit
    have := bound.1.2 tx h hit
    simp [clear] at this
  constructor
  · intro edge
    simp [edge] at drain
    refine ⟨?_, away drain.2⟩
    intro x hit j
    have b := bound.2 x hit j
    rw [drain.1] at b
    exact ⟨b.1 (by simp), b.2 (.inl (by simp))⟩
  · have member (c v : Nat) (hv : v ∈ vs) (h : v ∈ s.irq.inService c) :
        (c,v) ∈ owners vs q := by
      rw [stacks, mem_stack] at h
      simp [owners, hv, h]
    intro c v selected active
    have mem := member c v selected active
    have unique : owners vs q = [(c,v)] ∧ q.pins.marked = [] := by
      unfold valid at good
      split at good <;> try contradiction
      · rename_i empty
        simp [empty] at mem
      · rename_i one
        simp [one] at mem
        exact ⟨by rw [one, mem], List.isEmpty_iff.mp good⟩
    refine ⟨?_, away unique.2, ?_⟩
    · intro j w sel present
      simpa [unique.1] using member j w sel present
    · intro j h
      simp [h, unique.1] at write
      rw [write.1, stacks]
      exact ⟨rfl, write.2⟩

end Solver.Machine.Memory.Exclusive
