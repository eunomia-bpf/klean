import Solver.Llvm.Address

/-! Symbolic array indexing, out-of-range rejection and structure layout. -/
open Klean.Llvm Klean.Llvm.Address

private def element : List GepStep := [⟨.i 64, .reg "k"⟩]

private def memory (n : Nat) : Mem := (Mem.empty.alloc (4 * n)).1

private def array : Word := ptrOf 1 0

private def state (n k : Nat) : Rt := { mem := memory n, regs := [("k", .word k)] }

private theorem index (n k : Nat) (h : k < 2 ^ 63) :
    idxVal (state n k) ⟨.i 64, .reg "k"⟩ = some (k : Int) := by
  have load : evalVal (state n k) (Ty.i 64).bits (.reg "k") = some k := rfl
  simp only [idxVal, load, signedOf]
  exact congrArg some (ite_eq_left h)

/-- Every in-range index of an array of any length yields its element. -/
private theorem in_range (n k : Nat) (lt : k < n) (fits : 4 * n < 2 ^ 63) :
    gepOf (memory n) (.i 32) array (state n k) element = some (ptrOf 1 (4 * k)) := by
  have block : blockOf array = 1 := blockOf_ptrOf 1 (by decide)
  have offset : ofsOf array = 0 := ofsOf_ptrOf 1 (by decide)
  have size : allocSize (.i 32) = 4 := by decide
  have h := defined (m := memory n) (elem := .i 32) (base := array) (r := state n k)
    (steps := element) (blk := ⟨List.replicate (4 * n) 0, List.replicate (4 * n) false,
      List.replicate (4 * n) false, List.replicate (4 * n) none⟩) (d := (k : Int) * 4) (n := 4 * k)
    (by rw [element, path_element, index n k (by omega), size]; rfl)
    (by rw [block]; decide) (by rw [block]; rfl) (by rw [offset]; omega)
    (by rw [List.length_replicate]; omega) (by omega)
  rwa [block] at h

/-- The element past the end is rejected. -/
example : gepOf (memory 3) (.i 32) array (state 3 3) element = none := rfl

/-- A negative index from the start of the block is rejected. -/
example : gepOf (memory 3) (.i 32) array (state 3 (2 ^ 64 - 1)) element = none := by decide

/-- The result never leaves the block of its base, for every index value. -/
example (n k : Nat) (q : Word)
    (h : gepOf (memory n) (.i 32) array (state n k) element = some q) : blockOf q = 1 :=
  (provenance h).trans (blockOf_ptrOf 1 (by decide))

example : applyInstr (state 3 2) (some "p") (.gep (.i 32) (.int 64 0) []) =
    some ((state 3 2).set "p" (.word 0)) :=
  apply_gep (p := 0) (xs := []) rfl rfl rfl rfl

private def record : List Ty := [.i 8, .i 64, .i 32]

/-- Padding places the second field at offset 8; the fields stay disjoint. -/
example : fieldOffset (.agg record) 0 + allocSize (.i 8) ≤ fieldOffset (.agg record) 1 :=
  fields_apart (by decide) (by decide) rfl

/-- Array of records, then a member: the displacement ignores the memory. -/
example : path (.agg record) (state 0 0) 0 (.agg record)
    [⟨.i 64, .int 64 2⟩, ⟨.i 32, .int 32 2⟩] = some 64 := by decide

/-- `i24` elements are four bytes apart, although a store writes three. -/
example : path (.i 24) (state 0 0) 0 (.i 24) [⟨.i 64, .int 64 1⟩] = some 4 := by decide

example : path (.arr 3 (.i 24)) (state 0 0) 0 (.arr 3 (.i 24))
    [⟨.i 64, .int 64 1⟩, ⟨.i 64, .int 64 2⟩] = some 20 := by decide

/-- The next element starts inside a two-element block at byte 4. -/
example : gepOf (memory 2) (.i 24) array (state 2 1) element = some (ptrOf 1 4) := rfl

/-- A structure field after an `i24` starts past its allocation slot. -/
example : fieldOffset (.agg [.i 24, .i 8]) 1 = 4 ∧ typeSize (.agg [.i 24, .i 8]) = 8 ∧
    fieldOffset (.agg [.i 8, .i 48]) 1 = 8 := by decide

/-- A store through the second element leaves the first one's bytes intact. -/
example : (do
    let r ← applyInstr (state 2 0) (some "a") (.alloca (.i 24) (some (.int 64 2)))
    let r ← applyInstr r (some "q") (.gep (.i 24) (.reg "a") [⟨.i 64, .int 64 1⟩])
    let r ← applyInstr r none (.store (.i 24) (.reg "a") (.int 24 0x030201) 0)
    let r ← applyInstr r none (.store (.i 24) (.reg "q") (.int 24 0x060504) 0)
    let r ← applyInstr r (some "x") (.load (.i 24) (.reg "a") 0)
    evalVal r 24 (.reg "x")) = some 0x030201 := by decide
