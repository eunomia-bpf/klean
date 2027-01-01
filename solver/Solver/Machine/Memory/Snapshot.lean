import Solver.Machine.Memory.Region

namespace Solver.Machine.Memory.Snapshot
open Solver.Core Interrupt.Service

/-- Track all CPUs, including the interrupted code and nested handlers.
The service scan starts at delivery. The optional request scan covers the wait. -/
structure Cursor where
  active : Active
  dirty : List CpuId
  pins : Region.Pins

def initial : Cursor := ⟨[], [], ⟨[], []⟩⟩

def writes (r : Region) : Label → Bool
  | .vis (.memWrite _ _ a _ _ _) | .vis (.atomicRMW _ a _ _ _ _) => r.contains a
  | _ => false

/-- Enforce the read-only interval even for immediate writes under SC
and strong updates which themselves drain a store buffer. -/
def readOnly (r : Region) (q : Cursor) (l : Label) : Bool :=
  q.dirty.isEmpty && q.pins.marked.isEmpty && !writes r l

def guardStep (r : Region) (vectors : List Nat) (q : Cursor) (l : Label) : Bool :=
  !(q.active.any fun p => vectors.contains p.2) || readOnly r q l

def move (r : Region) (m : MemoryModel) (q : Cursor) (l : Label)
    (a : Active) (p : Region.Pins) : Cursor :=
  ⟨a, if Region.relevant l then r.advance m q.dirty l else q.dirty, p⟩

def scan (r : Region) (m : MemoryModel) (vectors : List Nat) (q : Cursor) : Trace → Bool
  | [] => q.active.isEmpty
  | l :: tr =>
    match update q.active l, Region.Pins.update r q.pins l with
    | some a, some p => guardStep r vectors q l && scan r m vectors (move r m q l a p) tr
    | _, _ => false

def check (r : Region) (m : MemoryModel) (vectors : List Nat) (script : Trace) : Bool :=
  vectors.all (fun v => script.any fun l => match l with
    | .vis (.irqDeliver _ w) => w == v
    | _ => false) && scan r m vectors initial script

variable {r : Region} {m : MemoryModel} {vs : List Nat} {q : Cursor} {l : Label} {tr : Trace}

/-- Omitting loads and silent propagation cannot hide interference.
At skipped steps the same pending obligations are still checked. -/
theorem expand (ok : scan r m vs q (tr.filter Region.observed) = true) :
    scan r m vs q tr = true := by
  induction tr generalizing q with
  | nil => exact ok
  | cons l tr ih =>
    by_cases keep : Region.observed l = true
    · simp only [List.filter_cons, keep, ↓reduceIte, scan] at ok ⊢
      split at ok <;> simp_all
    · simp only [List.filter_cons, ite_eq_right keep] at ok
      have rest := ih ok
      have skip : update q.active l = some q.active ∧
          Region.Pins.update r q.pins l = some q.pins ∧ Region.relevant l = false ∧
          writes r l = false := by
        cases l with
        | tau => exact ⟨rfl, rfl, rfl, rfl⟩
        | vis e => cases e <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact (keep rfl).elim
      have gate : guardStep r vs q l = true := by
        cases tr with
        | nil => simp [scan] at rest; simp [guardStep, rest]
        | cons j js =>
          simp only [scan] at rest
          split at rest <;> try contradiction
          have h := (Bool.and_eq_true_iff.mp rest).1
          simp [guardStep, readOnly, skip.2.2.2] at h ⊢
          grind
      simpa [scan, skip.1, skip.2.1, move, skip.2.2.1, gate] using rest

theorem uncons (ok : scan r m vs q (l :: tr) = true) :
    ∃ a p, update q.active l = some a ∧ Region.Pins.update r q.pins l = some p ∧
      guardStep r vs q l = true ∧ scan r m vs (move r m q l a p) tr = true := by
  simp only [scan] at ok
  split at ok <;> try contradiction
  exact ⟨_, _, by assumption, by assumption, Bool.and_eq_true_iff.mp ok⟩

variable {P : Platform} {M : MachineSemantics (platform P m)}
  {pending : State P m → List Transfer} {s t : State P m}

def Bound (r : Region) (q : Cursor) (s : State P m) (xs : List Transfer) : Prop :=
  q.pins.Covers r xs ∧ ∀ x, r.contains x = true → ∀ j, QueueBound m s.memorySys j x q.dirty

theorem advance_bound (queues : QueueProjection (P := P) (m := m) M)
    (dma : TransferFrame M pending) (step : M.step s l t)
    (bound : Bound r q s (pending s)) {a p} (pins : Region.Pins.update r q.pins l = some p) :
    Bound r (move r m q l a p) t (pending t) := by
  refine ⟨Region.Pins.update_sound (dma _ _ _ step) bound.1 pins, ?_⟩
  intro x hit j
  have next := projected_bound queues (Steps.single step) (bound.2 x hit j)
  have sub := Region.advance_sound (m := m) hit (List.Subset.refl q.dirty) l
  exact ⟨fun h => next.1 (mt (@sub j) h), fun h => next.2 (h.imp_left (mt (@sub j)))⟩

theorem at_prefix (queues : QueueProjection (P := P) (m := m) M)
    (dma : TransferFrame M pending) (run : Steps M s tr t)
    (bound : Bound r q s (pending s)) {rest : Trace}
    (ok : scan r m vs q (tr ++ rest) = true) :
    ∃ b, Bound r b t (pending t) ∧ scan r m vs b rest = true := by
  induction run generalizing q with
  | refl => exact ⟨q, bound, ok⟩
  | step first _ ih =>
    obtain ⟨a, p, _, pins, _, tail⟩ := uncons ok
    exact ih (advance_bound queues dma first bound pins) tail

theorem guard_sound {xs : List Transfer} (bound : Bound r q s xs)
    (gate : readOnly r q l = true)
    {x} (hit : r.contains x = true) :
    DrainedAt s.memorySys x ∧ (∀ tx ∈ xs, r.contains tx.pa = false) ∧ ¬ WritesByte x l := by
  simp [readOnly] at gate
  obtain ⟨⟨empty, clear⟩, noWrite⟩ := gate
  refine ⟨fun i => ?_, fun tx mem => ?_, ?_⟩
  · have b := bound.2 x hit i
    rw [empty] at b
    exact ⟨b.1 (by simp), b.2 (.inl (by simp))⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    have marked := bound.1.2 tx mem h
    simp [clear] at marked
  · intro write
    unfold WritesByte at write
    split at write <;> first | contradiction | simp [writes, write, hit] at noWrite

theorem protected_byte {xs : List Transfer} (bound : Bound r q s xs)
    {c v : Nat} (selected : v ∈ vs) (active : (c,v) ∈ q.active)
    (ok : scan r m vs q tr = true) {x} (hit : r.contains x = true) :
    DrainedAt s.memorySys x ∧ (∀ tx ∈ xs, r.contains tx.pa = false) ∧
    ∀ j tail, tr = j :: tail → ¬ WritesByte x j := by
  cases tr with
  | nil => simp [scan] at ok; simp [ok] at active
  | cons j tail =>
    obtain ⟨_, _, _, _, gate, _⟩ := uncons ok
    have live : (q.active.any fun p => vs.contains p.2) = true :=
      List.any_eq_true.mpr ⟨(c,v), active, by simp [selected]⟩
    unfold guardStep at gate
    rw [live] at gate
    obtain ⟨clean, away, safe⟩ := guard_sound bound (by simpa using gate) hit (l := j)
    exact ⟨clean, away, fun _ _ eq => (List.cons.inj eq).1 ▸ safe⟩

/-- A delivery can consume any routed source. Keep the region protected
until the upper bound on outstanding requests reaches zero. The service
scan independently covers each delivered handler through its return. -/
def waiting (r : Region) (m : MemoryModel) (v : Nat) (b : Interrupt.Census)
    (q : Cursor) : Trace → Bool
  | [] => b.pending == 0
  | l :: tr =>
    match b.tick v l, Region.Pins.update r q.pins l with
    | some next, some pins =>
      (b.pending == 0 || readOnly r q l) &&
        waiting r m v next (move r m q l q.active pins) tr
    | _, _ => false

def checkRequests (r : Region) (m : MemoryModel) (vs : List Nat) (tr : Trace) : Bool :=
  vs.all fun v => waiting r m v ⟨0, [], []⟩ initial tr

variable {v : Nat} {b : Interrupt.Census}

theorem waiting_step (ok : waiting r m v b q (l :: tr) = true) :
    ∃ next pins, b.tick v l = some next ∧ Region.Pins.update r q.pins l = some pins ∧
      (b.pending ≠ 0 → readOnly r q l = true) ∧
      waiting r m v next (move r m q l q.active pins) tr = true := by
  simp only [waiting] at ok
  split at ok <;> try contradiction
  obtain ⟨guarded, tail⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨_, _, by assumption, by assumption, fun h => by simpa [h] using guarded, tail⟩

theorem waiting_expand (ok : waiting r m v b q (tr.filter Region.observed) = true) :
    waiting r m v b q tr = true := by
  induction tr generalizing b q with
  | nil => exact ok
  | cons l tr ih =>
    by_cases keep : Region.observed l = true
    · simp only [List.filter_cons, keep, ↓reduceIte, waiting] at ok ⊢
      split at ok <;> simp_all
    · simp only [List.filter_cons, ite_eq_right keep] at ok
      have rest := ih ok
      have skip : Interrupt.signal v l = none ∧ Region.Pins.update r q.pins l = some q.pins ∧
          Region.relevant l = false ∧ writes r l = false := by
        cases l with
        | tau => exact ⟨rfl, rfl, rfl, rfl⟩
        | vis e => cases e <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact (keep rfl).elim
      have gate : b.pending ≠ 0 → q.dirty.isEmpty = true ∧ q.pins.marked.isEmpty = true := by
        intro h
        cases tr with
        | nil => simp [waiting, h] at rest
        | cons j js =>
          obtain ⟨_, _, _, _, clean, _⟩ := waiting_step rest
          exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (clean h)).1)
      simp only [waiting, Interrupt.Census.tick, skip.1, Option.map_none, Option.getD_none,
        skip.2.1, move, skip.2.2.1, Bool.false_eq_true, ↓reduceIte, rest, Bool.and_true]
      by_cases h : b.pending = 0
      · simp [h]
      · simp [readOnly, gate h, skip.2.2.2]

end Solver.Machine.Memory.Snapshot
