import Solver.Llvm.Private

/-! Private array updates whose length, indices and stored values are inputs. -/
open Klean.Llvm

private theorem fresh_wf (size : Nat) : (Mem.empty.alloc size).1.Wf :=
  Mem.alloc_wf Mem.empty_wf size

/-- Writing element `j` of an array of any length keeps element `i`. -/
theorem array_element (n i j x y : Nat) (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    ∃ first second, (Mem.empty.alloc (4 * n)).1.storeLE 1 (4 * i) 4 x = some first ∧
      first.storeLE 1 (4 * j) 4 y = some second ∧
      second.loadLE 1 (4 * i) 4 = some (x % 2 ^ 32) ∧
      second.loadLE 1 (4 * j) 4 = some (y % 2 ^ 32) ∧
      second.hasPoison 1 (4 * i) 4 = false := by
  have size : (Mem.empty.alloc (4 * n)).1.size 1 = 4 * n := by
    rw [Mem.alloc_size]; rfl
  obtain ⟨first, one⟩ := Mem.storeLE_some (m := (Mem.empty.alloc (4 * n)).1) (b := 1) (ofs := 4 * i) (w := 4) (v := x)
    (p := false) (fresh_wf _) (by omega)
  obtain ⟨wf, -, sizes, -⟩ := Mem.storeLE_spec (fresh_wf _) one
  obtain ⟨second, two⟩ := Mem.storeLE_some (b := 1) (ofs := 4 * j) (w := 4) (v := y)
    (p := false) wf (by rw [sizes, size]; omega)
  have apart : Apart 1 (4 * j) 4 1 (4 * i) 4 := by unfold Apart; omega
  refine ⟨first, second, one, two, ?_, Mem.loadLE_storeLE_same wf two, ?_⟩
  · rw [Mem.loadLE_storeLE_apart wf apart two, Mem.loadLE_storeLE_same (fresh_wf _) one]
  · rw [Mem.hasPoison_storeLE_apart wf apart two,
      Mem.hasPoison_storeLE_same (fresh_wf _) (by decide) one]

/-- An access past the end of the array has no successful store. -/
theorem past_end : (Mem.empty.alloc 8).1.storeLE 1 8 4 0 = none := rfl

/-- A new allocation cannot change a live earlier block. -/
theorem allocation_separate (m : Mem) (wf : m.Wf) (b ofs n w : Nat) (live : 0 < m.size b) :
    (m.alloc n).1.loadLE b ofs w = m.loadLE b ofs w :=
  Mem.loadLE_alloc (Nat.ne_of_lt (Mem.lt_next wf live))

/-- A store through `q` between a store and a load through `p` is invisible,
for any two addresses with separate ranges and any stored words. -/
theorem through_pointers {r s t : Rt} {p q x : Nat} (wf : r.mem.Wf)
    (hp : r.get "p" = some (.word p)) (hq : r.get "q" = some (.word q))
    (hx : r.get "x" = some (.word x))
    (apart : Apart (blockOf q) (ofsOf q) 4 (blockOf p) (ofsOf p) 4)
    (one : applyInstr r none (.store (.i 32) (.reg "p") (.reg "x") 4) = some s)
    (two : applyInstr s none (.store (.i 32) (.reg "q") (.reg "y") 4) = some t) :
    applyInstr t (some "v") (.load (.i 32) (.reg "p") 4) =
      some (t.bindResult (some "v") (.word (maskU 32 x))) := by
  have addr : evalVal r 64 (.reg "p") = some p := by simp [evalVal, evalScalar, hp, Scalar.concrete]
  have data : evalScalar r 32 (.reg "x") = some (.word x) := hx
  obtain ⟨_, _, _, mem, -, rfl⟩ := store_writes addr one
  have addr' : evalVal { r with mem } 64 (.reg "q") = some q := by
    have : ({ r with mem } : Rt).get "q" = some (.word q) := hq
    simp [evalVal, evalScalar, this, Scalar.concrete]
  have first := load_after_store (name' := some "v") (align' := 4) (ptr' := .reg "p") wf
    (by decide : Ty.bits (.i 32) ≤ 8 * typeSize (.i 32)) addr data
    (show evalVal { r with mem } 64 (.reg "p") = some p from addr) one
  rw [load_across_store (applyInstr_wf wf one).1 addr'
    (show evalVal { r with mem } 64 (.reg "p") = some p from addr)
    (show Apart (blockOf q) (ofsOf q) (typeSize (.i 32)) (blockOf p) (ofsOf p) (typeSize (.i 32))
      from apart) two, first]
  obtain ⟨_, _, _, mem', -, rfl⟩ := store_writes addr' two
  rfl
