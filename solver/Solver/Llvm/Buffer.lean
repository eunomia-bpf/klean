import Lean

/-! Byte-level safety for a projected sequence of fixed-offset accesses to
one live object. The initial prefix is supplied by its caller. A fresh stack
allocation has an empty prefix. A required output prefix includes padding. -/
namespace Klean.Llvm.Buffer

structure Access where
  write : Bool
  offset : Nat
  width : Nat

def written (init : Nat → Bool) (a : Access) (i : Nat) : Bool :=
  init i || (a.write && decide (a.offset ≤ i ∧ i < a.offset + a.width))

/-- The read rule requires every accessed byte to have been initialized.
The terminal rule checks every byte exported by the caller. -/
inductive Safe (size output : Nat) : (Nat → Bool) → List Access → Prop where
  | done {init} (h : ∀ i, i < output → init i = true) : Safe size output init []
  | step {init a rest}
      (bound : a.offset + a.width ≤ size)
      (ready : a.write = false → ∀ j, j < a.width → init (a.offset + j) = true)
      (next : Safe size output (written init a) rest) :
      Safe size output init (a :: rest)

def check (size output : Nat) : (Nat → Bool) → List Access → Bool
  | init, [] => (List.range output).all init
  | init, a :: rest =>
      decide (a.offset + a.width ≤ size) &&
      (a.write || (List.range a.width).all fun j => init (a.offset + j)) &&
      check size output (written init a) rest

theorem check_sound {size output : Nat} {init : Nat → Bool} {ops : List Access}
    (h : check size output init ops = true) : Safe size output init ops := by
  induction ops generalizing init with
  | nil =>
    exact .done fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
  | cons a rest ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    refine .step h.1.1 ?_ (ih h.2)
    intro read j hj
    exact List.all_eq_true.mp (h.1.2.resolve_left (by simp [read])) j (List.mem_range.mpr hj)

/-- An unsigned high-address sentinel range specified by signed offsets
relative to the address-space size. The guard rejects null and values
strictly above the extracted cutoff. -/
def validGuard (modulus : Nat) (lo hi cutoff : Int) : Bool :=
  decide (0 ≤ (modulus : Int) + cutoff ∧ cutoff < lo ∧ lo ≤ hi ∧ hi < 0)

theorem validGuard_sound {modulus : Nat} {lo hi cutoff : Int}
    (h : validGuard modulus lo hi cutoff = true) (p : Nat)
    (pass : ¬ (p = 0 ∨ (modulus : Int) + cutoff < p)) :
    p ≠ 0 ∧ ¬ ((modulus : Int) + lo ≤ p ∧ (p : Int) ≤ (modulus : Int) + hi) := by
  unfold validGuard at h
  have bounds := of_decide_eq_true h
  omega

end Klean.Llvm.Buffer
