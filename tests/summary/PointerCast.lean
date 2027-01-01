import Solver.Llvm.PointerCast

open Klean.Llvm
open Klean.Llvm.PointerCast

-- Pointer casts at the pointer width are the identity on the packed word.
example (p : Word) : ptrtoint 64 p = p := ptrtoint_64 p
example (v : Word) : inttoptr 64 v = v := inttoptr_64 v
example (p : Word) : inttoptr 64 (ptrtoint 64 p) = p := inttoptr_ptrtoint_64 p
example (p : Word) : ptrtoint 64 (inttoptr 64 p) = p := ptrtoint_inttoptr_64 p

-- Narrow casts keep exactly the w-bit mask.
example (p : Word) : ptrtoint 32 p = maskU 32 p := ptrtoint_eq_maskU (by decide) p
example (v : Word) : inttoptr 32 v = maskU 32 v := inttoptr_eq_maskU (by decide) v
example (p : Word) : inttoptr 32 (ptrtoint 32 p) = maskU 32 p :=
  inttoptr_ptrtoint (by decide) p
example (v : Word) : ptrtoint 32 (inttoptr 32 v) = maskU 32 v :=
  ptrtoint_inttoptr (by decide) v

-- Provenance (block and offset) is preserved at width 64.
example (p : Word) : blockOf (ptrtoint 64 p) = blockOf p := blockOf_ptrtoint_64 p
example (p : Word) : ofsOf (ptrtoint 64 p) = ofsOf p := ofsOf_ptrtoint_64 p
example (v : Word) : blockOf (inttoptr 64 v) = blockOf v := blockOf_inttoptr_64 v
example (v : Word) : ofsOf (inttoptr 64 v) = ofsOf v := ofsOf_inttoptr_64 v
example (b o : Nat) : ptrtoint 64 (ptrOf b o) = ptrOf b o := ptrtoint_64 _
example (b o : Nat) : blockOf (ptrtoint 64 (ptrOf b o)) = blockOf (ptrOf b o) :=
  blockOf_ptrtoint_64 _

-- Null and poison are fixed by every cast.
example (w : Nat) : ptrtoint w 0 = 0 := ptrtoint_null w
example (w : Nat) : inttoptr w 0 = 0 := inttoptr_null w
example (p : Word) : bitcast (.word p) = .word p := bitcast_word p
example : bitcast .poison = .poison := bitcast_poison
example (x : Scalar) : bitcast (bitcast x) = x := bitcast_involutive x

-- Distinct 64-bit values stay distinct after a cast.
example {p q : Word} (h : p ≠ q) : ptrtoint 64 p ≠ ptrtoint 64 q :=
  ptrtoint_64_ne h
example {v w : Word} (h : v ≠ w) : inttoptr 64 v ≠ inttoptr 64 w :=
  inttoptr_64_ne h
example : Function.Injective (ptrtoint 64) := ptrtoint_64_injective
example : Function.Injective (inttoptr 64) := inttoptr_64_injective
