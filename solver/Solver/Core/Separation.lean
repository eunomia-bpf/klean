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
import Solver.Core.ByteEffects

/-!
Adapted from https://github.com/eunomia-bpf/ebpfos at
450b71ea0f1f257ed20991217df94e96fea97e05 (MIT License),
formal/Core/Separation.lean and formal/Core/ByteEffects.lean. A frame may
observe any function of its region, including a multi-byte field.
-/

namespace Solver.Core.Separation
open ByteEffects

def Disjoint (r s : Region) : Prop := ∀ a, r a → ¬ s a

def Agree (visible : Region) (m n : PhysicalMemory) : Prop :=
  ∀ a, visible a → m a = n a

def Local {α : Type} (visible : Region) (observe : PhysicalMemory → α) : Prop :=
  ∀ m n, Agree visible m n → observe m = observe n

variable {r s t : Region} {m n : PhysicalMemory}

theorem disjoint_symm (h : Disjoint r s) : Disjoint s r :=
  fun a hs hr => h a hr hs

theorem disjoint_spans {a b : PhysAddr} {i j : Nat}
    (before : a.toNat + i ≤ b.toNat) (fits : b.toNat + j ≤ 2 ^ 64) :
    Disjoint (span a i) (span b j) := by
  intro p left right
  have l := (span_linear (by omega : a.toNat + i ≤ 2 ^ 64)).mp left
  have r := (span_linear fits).mp right
  omega

theorem disjoint_union (left : Disjoint r t) (right : Disjoint s t) :
    Disjoint (union r s) t := by
  intro a h
  exact h.elim (left a) (right a)

theorem frame_preserve (separate : Disjoint r s) (effect : WritesWithin r m n) :
    Agree s n m :=
  fun a seen => effect a (fun hit => separate a hit seen)

theorem disjoint_read {α : Type} {observe : PhysicalMemory → α}
    (locality : Local s observe) (separate : Disjoint r s) (effect : WritesWithin r m n) :
    observe n = observe m :=
  locality n m (frame_preserve separate effect)

theorem local_noninterference {base : PhysAddr} {width : Nat} {data : Nat → UInt8}
    (same : Agree s m n) :
    Agree s (write m base width data) (write n base width data) :=
  fun a ha => write_congr_at (same a ha)

theorem writes_commute {a b : PhysAddr} {i j : Nat} (x y : Nat → UInt8)
    (separate : Disjoint (span a i) (span b j)) (memory : PhysicalMemory) :
    write (write memory a i x) b j y = write (write memory b j y) a i x := by
  funext p
  by_cases hit : span b j p
  · rw [write_frame (disjoint_symm separate p hit)]
    exact write_congr_at (write_frame (disjoint_symm separate p hit))
  · rw [write_frame hit]
    exact write_congr_at (write_frame hit).symm

end Solver.Core.Separation
