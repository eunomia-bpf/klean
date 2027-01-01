import Solver.Llvm.Symbolic.Separation

/-! An array of any in-bounds length, filled with arbitrary 32-bit words. Every
element reads back its own word, and memory past the array keeps its response. -/
open Klean.Llvm.Symbolic.Separation Klean.Llvm.Effect Klean.Llvm.Effect.Hardware
open Solver.Core Solver.Machine

variable {p : Platform} {d : DeviceSpec}

private def fill (base : PhysAddr) (x : Nat → BitVec 32) (i : Nat) : Write :=
  { addr := element base 4 i, width := 4, value := (x i).toNat.toUInt64 }

private theorem filled (s : System p d) (base : PhysAddr) (x : Nat → BitVec 32)
    (count i : Nat) (extent : base.toNat + count * 4 < 2^64) (hi : i < count) :
    readResponse (p := p) (d := d) (storeAll s ((List.range count).map (fill base x)))
      (element base 4 i) 4 = .word (x i).toNat.toUInt64 := by
  have split : List.range count =
      List.range i ++ i :: (List.range (count - (i + 1))).map (i + 1 + ·) := by
    have : count = (i + 1) + (count - (i + 1)) := by omega
    conv => lhs; rw [this, List.range_add, List.range_succ]
    simp
  rw [split, List.map_append, List.map_cons]
  have bound : (element base 4 i).toNat + 4 ≤ 2^64 := by
    rw [element_toNat extent hi]; omega
  refine (readResponse_storeAll_last s _ _ (fill base x i) (Nat.zero_lt_succ _) bound ?_).trans ?_
  · intro b hb
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    exact element_separated (count := count) (Nat.le_refl 4) extent (by omega) hi (by omega)
  · have small : (x i).toNat < 2^32 := (x i).isLt
    simp [Write.response, fill, Nat.toUInt64, Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 2^32 < 2^64)),
      Nat.mod_eq_of_lt small]

private theorem past (s : System p d) (base q : PhysAddr) (x : Nat → BitVec 32)
    (count : Nat) (extent : base.toNat + count * 4 < 2^64)
    (after : base.toNat + count * 4 ≤ q.toNat) (fits : q.toNat + 4 ≤ 2^64) :
    readResponse (p := p) (d := d) (storeAll s ((List.range count).map (fill base x))) q 4 =
      readResponse (p := p) (d := d) s q 4 := by
  refine readResponse_storeAll s _ q 4 ?_ fits
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  have hj := List.mem_range.mp hj
  have := element_toNat extent hj
  exact .inl (by simp only [fill]; omega)

/-- Overlapping byte stores: the later byte is not framed away. -/
example : ¬ Separated (0 : UInt64) 4 (3 : UInt64) 1 := by
  unfold Separated; decide

example : Separated (0 : UInt64) 4 (4 : UInt64) 4 := by
  unfold Separated; decide
