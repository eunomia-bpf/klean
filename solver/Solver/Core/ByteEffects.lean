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
import Solver.Core.Step

/-!
Adapted from https://github.com/eunomia-bpf/ebpfos at
450b71ea0f1f257ed20991217df94e96fea97e05 (MIT License),
formal/Core/ByteEffects.lean. Footprints cover physical bytes at arbitrary
widths. A declared write includes bytes even when their values do not change.
-/

namespace Solver.Core.ByteEffects

abbrev Region := PhysAddr → Prop

def Within (actual allowed : Region) : Prop :=
  ∀ a, actual a → allowed a

def union (left right : Region) : Region := fun a => left a ∨ right a

/-- Modular offsets include the low addresses of a wrapping access. -/
def span (base : PhysAddr) (width : Nat) : Region :=
  fun a => (a - base).toNat < width

instance (base : PhysAddr) (width : Nat) : DecidablePred (span base width) :=
  fun a => inferInstanceAs (Decidable ((a - base).toNat < width))

/-- Pointwise effect of replacing a field, independent of byte order. -/
def write (m : PhysicalMemory) (base : PhysAddr) (width : Nat)
    (data : Nat → UInt8) : PhysicalMemory :=
  fun a => if span base width a then data (a - base).toNat else m a

/-- Extensional guarantee. Prove access authority separately with `Within`. -/
def WritesWithin (allowed : Region) (before after : PhysicalMemory) : Prop :=
  ∀ a, ¬ allowed a → after a = before a

variable {r s : Region} {m n k : PhysicalMemory} {base a : PhysAddr}
  {width : Nat} {data : Nat → UInt8}

/-- Linear interval arithmetic is valid only when the access does not wrap. -/
theorem span_linear (fits : base.toNat + width ≤ 2 ^ 64) :
    span base width a ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + width := by
  unfold span
  by_cases le : base ≤ a
  · rw [UInt64.toNat_sub_of_le _ _ le]
    rw [UInt64.le_iff_toNat_le] at le
    omega
  · rw [UInt64.le_iff_toNat_le] at le
    rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    omega

theorem write_congr_at (same : m a = n a) :
    write m base width data a = write n base width data a := by
  simp only [write, same]

theorem write_at (inside : span base width a) :
    write m base width data a = data (a - base).toNat :=
  ite_eq_left inside

theorem write_frame (outside : ¬ span base width a) :
    write m base width data a = m a :=
  ite_eq_right outside

theorem WritesWithin.mono (h : WritesWithin r m n) (subset : Within r s) :
    WritesWithin s m n :=
  fun p out => h p (fun hp => out (subset p hp))

theorem write_visible_frame (allowed : Within (span base width) r) :
    WritesWithin r m (write m base width data) :=
  fun p out => write_frame (fun hp => out (allowed p hp))

theorem WritesWithin.seq (first : WritesWithin r m n) (second : WritesWithin s n k) :
    WritesWithin (union r s) m k :=
  fun p out => (second p (fun h => out (.inr h))).trans (first p (fun h => out (.inl h)))

/-- Per-step evidence is required even for silent propagation. -/
theorem protected_history {P : Platform} {M : MachineSemantics P} {x y : MachineState P}
    {tr : Trace} (run : Steps M x tr y)
    (bounded : ∀ u l v, l ∈ tr → Reachable M x u → M.step u l v → WritesWithin r u.memory v.memory) :
    WritesWithin r x.memory y.memory := by
  induction run with
  | refl => exact fun _ _ => rfl
  | step first _ ih =>
    have tail := ih fun u l v member hu step => by
      obtain ⟨t, path⟩ := hu
      exact bounded u l v (List.mem_cons_of_mem _ member) ⟨_, .step first path⟩ step
    intro p out
    exact (tail p out).trans (bounded _ _ _ List.mem_cons_self (.refl _) first p out)

end Solver.Core.ByteEffects
