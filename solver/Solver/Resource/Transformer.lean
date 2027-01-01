/-!
# Counter resource transformers

A finite action sequence on a nonnegative counter is described by the least
entry value at which it never underflows, its net change, and its largest rise.
`run_eq_some` shows that the inferred entry requirement is exact.
-/

namespace Solver.Resource

structure Tx where
  req : Nat
  delta : Int
  peak : Nat
  deriving Repr, DecidableEq

namespace Tx

def one : Tx := ⟨0, 0, 0⟩
def acquire : Tx := ⟨0, 1, 1⟩
def release : Tx := ⟨1, -1, 0⟩

def seq (a b : Tx) : Tx :=
  ⟨max a.req (b.req - a.delta).toNat, a.delta + b.delta, max a.peak (a.delta + b.peak).toNat⟩

theorem seq_assoc (a b c : Tx) : (a.seq b).seq c = a.seq (b.seq c) := by
  simp only [seq, mk.injEq]
  omega

theorem one_seq (a : Tx) : one.seq a = a := by
  cases a
  simp only [seq, one, mk.injEq]
  omega

/-- The net change of an execution neither undershoots its entry requirement
nor exceeds its peak. The right identity needs this. -/
def WellFormed (a : Tx) : Prop := 0 ≤ (a.req : Int) + a.delta ∧ a.delta ≤ a.peak

theorem WellFormed.seq {a b : Tx} (ha : a.WellFormed) (hb : b.WellFormed) :
    (a.seq b).WellFormed := by
  obtain ⟨low, high⟩ := ha
  obtain ⟨low', high'⟩ := hb
  simp only [WellFormed, Tx.seq]
  omega

theorem seq_one {a : Tx} (h : a.WellFormed) : a.seq one = a := by
  cases a
  simp only [WellFormed] at h
  simp only [Tx.seq, one, mk.injEq]
  omega

end Tx

/-- `true` acquires and `false` releases. Releasing at zero fails. -/
def run : Nat → List Bool → Option Nat
  | n, [] => some n
  | n, true :: t => run (n + 1) t
  | 0, false :: _ => none
  | n + 1, false :: t => run n t

def ofTrace : List Bool → Tx
  | [] => .one
  | b :: t => (if b then Tx.acquire else Tx.release).seq (ofTrace t)

theorem ofTrace_append (s t : List Bool) : ofTrace (s ++ t) = (ofTrace s).seq (ofTrace t) := by
  induction s with
  | nil => exact (Tx.one_seq _).symm
  | cons b s ih => simp only [List.cons_append, ofTrace, ih, Tx.seq_assoc]

theorem ofTrace_wellFormed (t : List Bool) : (ofTrace t).WellFormed := by
  induction t with
  | nil => simp [ofTrace, Tx.one, Tx.WellFormed]
  | cons b t ih =>
    refine Tx.WellFormed.seq ?_ ih
    cases b <;> simp [Tx.WellFormed, Tx.acquire, Tx.release]

/-- Execution succeeds exactly from entry values meeting the requirement. -/
theorem run_eq_some (t : List Bool) (n m : Nat) :
    run n t = some m ↔ (ofTrace t).req ≤ n ∧ (m : Int) = n + (ofTrace t).delta := by
  induction t generalizing n with
  | nil => simp only [run, ofTrace, Tx.one, Option.some.injEq]; omega
  | cons b t ih =>
    cases b
    · cases n with
      | zero =>
        simp only [run, ofTrace, Tx.seq, Tx.release, Bool.false_eq_true, ite_false, reduceCtorEq,
          false_iff]
        omega
      | succ n =>
        simp only [run, ih, ofTrace, Tx.seq, Tx.release, Bool.false_eq_true, ite_false]
        omega
    · simp only [run, ih, ofTrace, Tx.seq, Tx.acquire, ite_true]
      omega

/-- No successful prefix rises above the recorded peak. -/
theorem run_prefix_le (t : List Bool) (k n m : Nat) (h : run n (t.take k) = some m) :
    m ≤ n + (ofTrace t).peak := by
  induction t generalizing k n with
  | nil => simp [run] at h; omega
  | cons b t ih =>
    cases k with
    | zero => simp [run] at h; omega
    | succ k =>
      rw [List.take_succ_cons] at h
      cases b
      · cases n with
        | zero => simp [run] at h
        | succ n =>
          have := ih k n (by simpa [run] using h)
          simp only [ofTrace, Tx.seq, Tx.release, Bool.false_eq_true, ite_false]
          omega
      · have := ih k (n + 1) (by simpa [run] using h)
        simp only [ofTrace, Tx.seq, Tx.acquire, ite_true]
        omega

end Solver.Resource
