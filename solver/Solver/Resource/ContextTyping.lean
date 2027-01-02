/-
SPDX-License-Identifier: MIT
MIT License

Copyright (c) 2026 Eunomia Labs

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Solver.Resource.Compose

/-!
Adapted from https://github.com/eunomia-bpf/ebpfos at
450b71ea0f1f257ed20991217df94e96fea97e05 (MIT License),
formal/Core/ContextTyping.lean and formal/Core/Resources.lean. Interpret
the existing counter as preemption depth and retain its failure flag.
-/

namespace Solver.Resource.ContextTyping

inductive Kind where
  | task | softirq | hardirq | nmi
  deriving DecidableEq, Repr

def Kind.rank : Kind → Nat
  | .task => 0
  | .softirq => 1
  | .hardirq => 2
  | .nmi => 3

/-- Higher ranks impose stricter execution requirements. -/
def Kind.join (a b : Kind) := if a.rank ≤ b.rank then b else a
def Kind.meet (a b : Kind) := if a.rank ≤ b.rank then a else b

theorem Kind.join_le (a b c : Kind) :
    (a.join b).rank ≤ c.rank ↔ a.rank ≤ c.rank ∧ b.rank ≤ c.rank := by
  unfold join
  split <;> omega

theorem Kind.le_meet (a b c : Kind) :
    a.rank ≤ (b.meet c).rank ↔ a.rank ≤ b.rank ∧ a.rank ≤ c.rank := by
  unfold meet
  split <;> omega

structure Context where
  kind : Kind
  irqOff : Bool
  atomic : Bool

def Context.nest (c : Context) (k : Kind) : Context :=
  { c with kind := c.kind.join k }

def sleepAllowed (c : Context) (s : State) : Prop :=
  c.kind = .task ∧ c.irqOff = false ∧ c.atomic = false ∧ s.count = 0 ∧ s.failed = false

instance (c : Context) (s : State) : Decidable (sleepAllowed c s) := by
  unfold sleepAllowed
  infer_instance

variable {c : Context} {s u : State}

theorem sleeping_requires_task (h : sleepAllowed c s) : c.kind = .task := h.1

theorem interrupt_no_sleep (irq : c.kind ≠ .task) : ¬ sleepAllowed c s :=
  fun h => irq h.1

theorem masked_no_sleep (off : c.irqOff = true) : ¬ sleepAllowed c s :=
  fun h => Bool.noConfusion (off.symm.trans h.2.1)

theorem atomic_no_sleep (atomic : c.atomic = true) : ¬ sleepAllowed c s :=
  fun h => Bool.noConfusion (atomic.symm.trans h.2.2.1)

theorem preempt_disabled_no_sleep (held : 0 < s.count) : ¬ sleepAllowed c s :=
  fun h => Nat.ne_of_gt held h.2.2.2.1

theorem sleep_nested {k : Kind} :
    sleepAllowed (c.nest k) s ↔ sleepAllowed c s ∧ k = .task := by
  cases c with
  | mk kind irq atomic =>
    cases kind <;> cases k <;> simp [sleepAllowed, Context.nest, Kind.join, Kind.rank]

/-- A positive acquisition on the concrete stack establishes the restriction. -/
theorem acquire_no_sleep {t : Tree} {count n f b rest mark stack}
    (positive : 0 < n)
    (step : Step t ⟨count, false, ⟨f, b, .acq n :: rest, mark⟩ :: stack⟩ u) :
    ¬ sleepAllowed c u := by
  cases step
  apply preempt_disabled_no_sleep
  simp only
  omega

/-- A checked zero-peak function cannot transiently disable preemption. -/
theorem checked_sleepable {t : Tree} {f : Nat} {fn : Fn} {block : Block}
    (ok : check t = true) (lookup : t.lookup f = some fn) (entry : fn.blocks[0]? = some block)
    (req : fn.sum.req = 0) (peak : fn.sum.peak = 0)
    (start : sleepAllowed c (initial f block 0)) (path : Steps t (initial f block 0) u) :
    sleepAllowed c u := by
  have safe := sound ok lookup entry (Nat.le_of_eq req) path
  have bound := safe.bounded
  exact ⟨start.1, start.2.1, start.2.2.1, by omega, safe.noUnderflow⟩

/-- Attribute each actual resource step to a live participant. -/
structure ResourceSystem (Actor : Type) (t : Tree) where
  live : Actor → Prop
  behavior : Actor → State → State → Prop
  invariant : Actor → State → Prop
  covers : ∀ x y, Step t x y → ∃ p, live p ∧ behavior p x y

variable {Actor : Type} {t : Tree} {sys : ResourceSystem Actor t}

structure ResourceLocalCertificates (system : ResourceSystem Actor t) : Prop where
  own : ∀ p, system.live p → ∀ x y, system.invariant p x → system.behavior p x y →
    system.invariant p y
  peer : ∀ p q, system.live p → system.live q → p ≠ q → ∀ x y,
    system.invariant p x → system.invariant q x → system.behavior p x y → system.invariant q y

def ResourceAccepted (system : ResourceSystem Actor t) (x : State) : Prop :=
  ∀ p, system.live p → system.invariant p x

theorem resource_step_preserves (cert : ResourceLocalCertificates sys)
    (accepted : ResourceAccepted sys s) (step : Step t s u) : ResourceAccepted sys u := by
  obtain ⟨p, live, action⟩ := sys.covers s u step
  intro q hq
  by_cases same : p = q
  · subst q
    exact cert.own p live s u (accepted p live) action
  · exact cert.peer p q live hq same s u (accepted p live) (accepted q hq) action

theorem resource_composition (cert : ResourceLocalCertificates sys)
    (accepted : ResourceAccepted sys s) (path : Steps t s u) : ResourceAccepted sys u := by
  induction path with
  | refl => exact accepted
  | tail _ step ih => exact resource_step_preserves cert ih step

end Solver.Resource.ContextTyping
