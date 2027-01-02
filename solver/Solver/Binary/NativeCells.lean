/-
SPDX-License-Identifier: MIT
Adapted from eunomia-bpf/ebpfos@450b71ea formal/Core/NativeCells.lean and NativePointer.lean
https://github.com/eunomia-bpf/ebpfos/tree/450b71ea0f1f257ed20991217df94e96fea97e05/formal/Core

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
import Solver.Binary.Artifact
import Solver.Core.ByteEffects

namespace Solver.Binary.NativeCells
open Solver.Core Solver.Machine.Image Solver.Binary.Artifact

/-- Naturally aligned scalar cells. Check the end in Nat before narrowing
any address, including the last byte at the top of physical memory. -/
def Fits (base size : Nat) (p : PhysAddr) (width : Nat) : Prop :=
  (width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) ∧ p.toNat % width = 0 ∧
  base ≤ p.toNat ∧ p.toNat + width ≤ base + size ∧ base + size ≤ 2^64

instance (b n : Nat) (p : PhysAddr) (w : Nat) : Decidable (Fits b n p w) := by
  unfold Fits
  infer_instance

def check (base size : Nat) (p : PhysAddr) (width : Nat) : Bool :=
  decide (Fits base size p width)

variable {base size width : Nat} {p : PhysAddr}

theorem address_aligned (h : check base size p width = true) :
    p.toNat % width = 0 ∧ p.toNat + width ≤ base + size :=
  let ok : Fits base size p width := of_decide_eq_true h
  ⟨ok.2.1, ok.2.2.2.1⟩

def pointer (p : PhysAddr) (i : Fin width) : PhysAddr := UInt64.ofNat (p.toNat + i.val)

theorem address_bounded (h : check base size p width = true) (i : Fin width) :
    (pointer p i).toNat = p.toNat + i.val ∧
    base ≤ (pointer p i).toNat ∧ (pointer p i).toNat < base + size := by
  obtain ⟨_, _, lo, hi, top⟩ : Fits base size p width := of_decide_eq_true h
  have small : p.toNat + i.val < 2^64 := by omega
  have exactAddr : (pointer p i).toNat = p.toNat + i.val := by simp [pointer, Nat.mod_eq_of_lt small]
  rw [exactAddr]
  omega

theorem address_injective (h : check base size p width = true) {i j : Fin width}
    (same : pointer p i = pointer p j) : i = j := by
  have e := (address_bounded h i).1.symm.trans
    ((congrArg UInt64.toNat same).trans (address_bounded h j).1)
  exact Fin.ext (Nat.add_left_cancel e)

/-- The typed indices cover exactly the physical footprint, so the same
bounds justify both the loaded bytes and the field authority check. -/
theorem span_iff (h : check base size p width = true) (a : PhysAddr) :
    ByteEffects.span p width a ↔ ∃ i : Fin width, pointer p i = a := by
  obtain ⟨_, _, _, hi, top⟩ : Fits base size p width := of_decide_eq_true h
  rw [ByteEffects.span_linear (by omega)]
  constructor
  · intro inside
    let i : Fin width := ⟨a.toNat - p.toNat, by omega⟩
    refine ⟨i, UInt64.toNat_inj.mp ?_⟩
    rw [(address_bounded h i).1]
    exact Nat.add_sub_of_le inside.1
  · rintro ⟨i, rfl⟩
    rw [(address_bounded h i).1]
    omega

/-- A width-indexed view of the very same physical bytes used by fetch. -/
def cell (m : PhysicalMemory) (p : PhysAddr) (width : Nat) : Fin width → UInt8 :=
  fun i => m (pointer p i)

theorem read_pack (m : PhysicalMemory) (p : PhysAddr) (width : Nat) :
    fetch m p.toNat width = List.ofFn (cell m p width) := by
  apply List.ext_getElem (by simp [fetch_length])
  intro i _ hi
  simp [fetch_range, cell, pointer]

/-- File-backed cells agree byte-for-byte with the existing binary
artifact slice. No extra instruction or word decoding is needed. -/
theorem typed_bytes {r : Mapping} {f : File} {img : Image} {m : PhysicalMemory}
    {exec : Bool} (valid : r.ok f) (mem : r.segment f exec ∈ img.segments)
    (loaded : Loaded img m) (h : check r.base r.len p width = true) :
    List.ofFn (cell m p width) = f.slice (r.off + (p.toNat - r.base)) width := by
  obtain ⟨_, _, lo, hi, _⟩ : Fits r.base r.len p width := of_decide_eq_true h
  rw [← read_pack]
  exact fetch_slice valid mem loaded lo hi

end Solver.Binary.NativeCells
