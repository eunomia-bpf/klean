import Solver.Core.MustReach

/-! Generic equivalence calculus for bounded output advances.

Every definition and theorem here is parameterized over abstract bounds
and tables. No target symbol, encoding constant, or table content appears
in this file: a concrete patch instantiates the parameters, and the
kernel checks the instantiated statement. The stream theorem is
unbounded: it holds for every number of steps `n`, with no fuel. -/

namespace Solver.Certificate.PatchEquiv

section RangeGuard

/-- A two-coordinate guard: below `lo` the second coordinate is bounded
by `hi`; at or above `lo` (still below `hi`) it is bounded by `hiBad`. -/
def RangeGuard (lo hi loBad hiBad : Nat) (c d : Nat) : Prop :=
  (c < lo ∧ d < hi) ∨ (loBad ≤ c ∧ c < hi ∧ d ≤ hiBad)

theorem RangeGuard.c_le {lo hi loBad hiBad c d : Nat} (hlo : lo ≤ hi)
    (_hloBad : loBad ≤ hi) (h : RangeGuard lo hi loBad hiBad c d) : c < hi := by
  rcases h with ⟨hc, -⟩ | ⟨-, hc, -⟩ <;> omega

theorem RangeGuard.d_bound {lo hi loBad hiBad c d : Nat}
    (h : RangeGuard lo hi loBad hiBad c d) : d < hi ∨ d ≤ hiBad := by
  rcases h with ⟨-, hd⟩ | ⟨-, -, hd⟩
  · exact Or.inl hd
  · exact Or.inr hd

theorem RangeGuard.c_lt_hiBad_or {lo hi loBad hiBad c d : Nat}
    (hlo : lo ≤ loBad)
    (h : RangeGuard lo hi loBad hiBad c d) (hloBad : loBad ≤ c) : d ≤ hiBad := by
  rcases h with ⟨hc, -⟩ | ⟨-, -, hd⟩
  · omega
  · exact hd

end RangeGuard

section TableShift

/-- Count of table entries not exceeding `x`. -/
def cntLe (table : List Nat) (x : Nat) : Nat :=
  (table.filter fun v => v ≤ x).length

theorem cntLe_le_length (table : List Nat) (x : Nat) :
    cntLe table x ≤ table.length :=
  List.length_filter_le _ _

theorem cntLe_mono {table : List Nat} {x y : Nat} (h : x ≤ y) :
    cntLe table x ≤ cntLe table y := by
  induction table with
  | nil => simp [cntLe]
  | cons v t ih =>
    unfold cntLe at ih ⊢
    rw [List.filter_cons, List.filter_cons]
    split <;> split <;> simp_all <;> omega

/-- A shifted cursor: `base` plus the number of table entries at or
below `x`. -/
def shift (table : List Nat) (base x : Nat) : Nat := base + cntLe table x

theorem shift_upper_bound (table : List Nat) (base x : Nat) :
    shift table base x ≤ base + table.length := by
  unfold shift
  have h := cntLe_le_length table x
  omega

theorem shift_mono {table : List Nat} {base x y : Nat} (h : x ≤ y) :
    shift table base x ≤ shift table base y := by
  unfold shift
  have h' := cntLe_mono (table := table) h
  omega

theorem shift_of_guard {lo hi loBad hiBad : Nat} {c d : Nat}
    (_h : RangeGuard lo hi loBad hiBad c d) (table : List Nat) (base : Nat) :
    shift table base c ≤ base + table.length :=
  shift_upper_bound table base c

end TableShift

section OutputAdvance

/-- A guarded advance: the step fits the step bound, fits the remaining
output budget, and the cursor plus budget do not wrap. -/
def GuardedStep (maxStep : Nat) (k out outb : UInt64) : Prop :=
  k.toNat ≤ maxStep ∧ k.toNat ≤ outb.toNat ∧ out.toNat + outb.toNat < 2 ^ 64

private theorem toNat_add_eq {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt h

private theorem toNat_sub_eq {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt64.toNat_sub]
  have ha := a.toNat_lt
  by_cases hb0 : b.toNat = 0
  · rw [hb0]; simp
  · have hb : 1 ≤ b.toNat := Nat.pos_of_ne_zero hb0
    have hlt : a.toNat - b.toNat < 2 ^ 64 := by omega
    rw [show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private theorem le_of_toNat {a b : UInt64} (h : a.toNat ≤ b.toNat) : a ≤ b :=
  UInt64.le_iff_toNat_le.mpr h

theorem out_le_out_add {maxStep : Nat} {k out outb : UInt64}
    (h : GuardedStep maxStep k out outb) : out ≤ out + k := by
  obtain ⟨-, hko, hcap⟩ := h
  apply le_of_toNat
  rw [toNat_add_eq (by omega : out.toNat + k.toNat < 2 ^ 64)]
  omega

theorem out_add_le_out_add_outb {maxStep : Nat} {k out outb : UInt64}
    (h : GuardedStep maxStep k out outb) : out + k ≤ out + outb := by
  obtain ⟨-, hko, hcap⟩ := h
  apply le_of_toNat
  rw [toNat_add_eq (by omega : out.toNat + k.toNat < 2 ^ 64),
    toNat_add_eq hcap]
  omega

theorem out_add_le_out_add_maxStep {maxStep : Nat} {k out outb : UInt64}
    (h : GuardedStep maxStep k out outb) (hmax : maxStep ≤ outb.toNat)
    (hlt : maxStep < 2 ^ 64) : out + k ≤ out + UInt64.ofNat maxStep := by
  obtain ⟨hk, -, hcap⟩ := h
  have hklt := k.toNat_lt
  have houtlt := out.toNat_lt
  apply le_of_toNat
  have hof : (UInt64.ofNat maxStep).toNat = maxStep := by
    have h1 : (UInt64.ofNat maxStep).toNat = maxStep % 2 ^ 64 := rfl
    rw [h1]; exact Nat.mod_eq_of_lt hlt
  rw [toNat_add_eq (by omega : out.toNat + k.toNat < 2 ^ 64),
    toNat_add_eq (by rw [hof]; omega : out.toNat + (UInt64.ofNat maxStep).toNat < 2 ^ 64), hof]
  omega

theorem outb_sub_lt {maxStep : Nat} {k out outb : UInt64}
    (h : GuardedStep maxStep k out outb) (hk : 1 ≤ k.toNat) :
    outb - k < outb := by
  obtain ⟨-, hko, -⟩ := h
  rw [UInt64.lt_iff_toNat_lt, toNat_sub_eq hko]
  omega

theorem outb_sub_le {maxStep : Nat} {k out outb : UInt64}
    (h : GuardedStep maxStep k out outb) : outb - k ≤ outb := by
  obtain ⟨-, hko, -⟩ := h
  rw [UInt64.le_iff_toNat_le, toNat_sub_eq hko]
  omega

theorem capacity_preserved {maxStep : Nat} {k out outb : UInt64}
    (h : GuardedStep maxStep k out outb) :
    (out + k).toNat + (outb - k).toNat = out.toNat + outb.toNat := by
  obtain ⟨-, hko, hcap⟩ := h
  rw [toNat_add_eq (by omega : out.toNat + k.toNat < 2 ^ 64), toNat_sub_eq hko]
  omega

/-- Unguarded advance by the maximal word underflows: some cursor does
not satisfy `out ≤ out + k` when `k` is unconstrained. -/
theorem pre_fix_underflow_witness :
    ∃ out : UInt64, ¬ out ≤ out + UInt64.ofNat (2 ^ 64 - 1) :=
  ⟨1, by decide⟩

end OutputAdvance

section Stream

open Solver.Core

/-- One stream step consumes one iteration and advances the cursor by a
guarded step. -/
def StreamStep (maxStep : Nat) : (Nat × UInt64 × UInt64) → (Nat × UInt64 × UInt64) → Prop
  | (n + 1, out, outb), (m, out', outb') =>
      m = n ∧ ∃ k, GuardedStep maxStep k out outb ∧
        out' = out + k ∧ outb' = outb - k
  | _, _ => False

/-- Unbounded stream advance: for every number of steps `n`, provided
each state admits a guarded nonzero step, every maximal run reaches
zero remaining iterations without cursor underflow or budget wrap. -/
theorem stream_advance_total (maxStep : Nat) :
    ∀ (n : Nat) (out outb : UInt64),
      out.toNat + outb.toNat < 2 ^ 64 →
      (∀ out outb, out.toNat + outb.toNat < 2 ^ 64 →
        ∃ k, GuardedStep maxStep k out outb ∧ 1 ≤ k.toNat) →
      MustReach (StreamStep maxStep) (fun s => s.1 = 0) (n, out, outb) := by
  intro n
  induction n with
  | zero =>
    intro out outb _ _
    exact .done rfl
  | succ n ih =>
    intro out outb hcap hstep
    obtain ⟨k, hk, -⟩ := hstep out outb hcap
    refine .next ⟨(n, out + k, outb - k), ?_⟩ ?_
    · exact ⟨rfl, k, hk, rfl, rfl⟩
    · rintro ⟨m, out', outb'⟩ ⟨hm, k', hk', hout', houtb'⟩
      subst hm
      subst hout'
      subst houtb'
      exact ih (out + k') (outb - k') (capacity_preserved hk' ▸ hcap) hstep

end Stream

end Solver.Certificate.PatchEquiv
