import Solver.Certificate.FrameContract

/-! Negative soundness tests for `CutpointCert.check`, the coverage gate
that `check_sound` consumes: every site must be named exactly once, by a
library entry whose `atSite` is that site. A swapped, duplicated,
missing, extra, or out-of-range certificate entry, and a library whose
entries sit at the wrong sites, must all be rejected, while the
untampered certificate is accepted. Each rejection is a kernel
computation paired with the untampered case, so a checker that rejected
everything (or accepted everything) fails. These are concrete
fixed-input replays of the checker, not unbounded proofs: they pin the
definition that `check_sound` lifts to `MustReach` for arbitrary
indices. -/

open Solver.Certificate Solver.Core

-- The index parity is the site. From any index the step advances to a
-- state satisfying `post`, so a rule at either site is provable.
private def site : Nat → Fin 2 := fun i => ⟨i % 2, Nat.mod_lt i (by decide)⟩
private def step : Nat → Nat → Prop := fun a b => b = a + 1
private def inv : Nat → Nat → Prop := fun i s => s = i
private def post : Nat → Prop := fun s => 1 ≤ s
private def rank : Nat → Nat := fun i => i

private def mkRule (k : Fin 2) : CutpointCert.Rule site step inv post rank Nat.lt := by
  refine ⟨k, fun i _ => ⟨fun s hs => ?_⟩⟩
  rw [hs]
  exact ⟨⟨i + 1, rfl⟩, fun t ht => by subst ht; exact MustReach.done (Or.inl (Nat.le_add_left 1 i))⟩

private def lib : CutpointCert.Library site step inv post rank Nat.lt :=
  #[mkRule 0, mkRule 1]

-- The untampered certificate names each site once, in site order.
example : CutpointCert.check lib ⟨#[0, 1]⟩ = true := by decide +kernel

-- Swapping the two entries sends site 0 a rule proved for site 1.
example : CutpointCert.check lib ⟨#[1, 0]⟩ = false := by decide +kernel
-- Duplicating one entry leaves the other site with the wrong rule.
example : CutpointCert.check lib ⟨#[0, 0]⟩ = false := by decide +kernel
example : CutpointCert.check lib ⟨#[1, 1]⟩ = false := by decide +kernel
-- An out-of-range library index has no entry to check.
example : CutpointCert.check lib ⟨#[0, 2]⟩ = false := by decide +kernel
example : CutpointCert.check lib ⟨#[2, 1]⟩ = false := by decide +kernel
-- A short certificate does not cover every site.
example : CutpointCert.check lib ⟨#[0]⟩ = false := by decide +kernel
example : CutpointCert.check lib ⟨#[]⟩ = false := by decide +kernel
-- An extra entry breaks the one-entry-per-site shape.
example : CutpointCert.check lib ⟨#[0, 1, 0]⟩ = false := by decide +kernel

-- Swapping the library puts the site-1 rule at index 0, so the
-- untampered certificate now names the wrong rule for site 0.
example : CutpointCert.check #[mkRule 1, mkRule 0] ⟨#[0, 1]⟩ = false := by decide +kernel
-- A duplicated library entry likewise fails the second site.
example : CutpointCert.check #[mkRule 0, mkRule 0] ⟨#[0, 1]⟩ = false := by decide +kernel
example : CutpointCert.check #[mkRule 1, mkRule 1] ⟨#[0, 1]⟩ = false := by decide +kernel
-- An empty library has nothing to cover any site with.
example : CutpointCert.check (lib := (#[] : CutpointCert.Library site step inv post rank Nat.lt))
    ⟨#[0, 1]⟩ = false := by decide +kernel
