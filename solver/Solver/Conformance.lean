import Solver.BPF
import Lean.Data.Json

/-!
Deterministic conformance vectors derived from the verified models in
`Klean.BPF` (`roundRecLen`, `hasSpace`, `commitWakeup`).  A runtime
(`bpflean`, `bpftime`, or the C extracts) can be cross-checked mechanically
against these vectors: for each vector the model result must equal the
recorded expected value, and the runtime must agree.
-/
namespace Klean.Conformance

open Klean.BPF Lean

/-- A conformance vector: function name, inputs, expected result. -/
structure Vector where
  fn : String
  inputs : List Nat
  expected : Nat
  deriving Repr

/-- `roundRecLen` vectors `(size, expected)`. -/
def roundVectors : List (List Nat × Nat) :=
  [([0], 8), ([1], 16), ([7], 16), ([8], 16), ([9], 24), ([16], 24),
   ([24], 32), ([100], 112)]

/-- `hasSpace` vectors `(mask, newProd, cons, pend, overwrite, expected)`
where the expected value is `1` for `true` and `0` for `false`. -/
def spaceVectors : List (List Nat × Nat) :=
  [([15, 4, 0, 0, 0], 1), ([15, 16, 0, 0, 0], 0), ([15, 16, 0, 0, 1], 0),
   ([15, 16, 2, 1, 0], 1), ([15, 20, 5, 5, 1], 1), ([7, 9, 2, 1, 0], 0),
   ([7, 9, 2, 1, 1], 0), ([0, 1, 0, 0, 0], 0), ([0, 1, 1, 0, 0], 0),
   ([0, 1, 0, 0, 1], 0), ([255, 256, 1, 0, 0], 0), ([255, 256, 1, 1, 0], 1),
   ([15, 16, 1, 1, 0], 1), ([15, 16, 1, 2, 1], 1)]

/-- `commitWakeup` vectors `(mask, consPos, recPos, flags, expected)` where the
consumer position is the wrapped `consPos & mask`. -/
def wakeVectors : List (List Nat × Nat) :=
  [([15, 4, 4, 0], 1), ([15, 4, 3, 0], 0), ([15, 4, 4, 1], 0),
   ([15, 4, 3, 2], 1), ([15, 4, 4, 2], 1), ([7, 12, 4, 0], 1),
   ([7, 11, 4, 0], 0), ([3, 3, 7, 1], 0), ([3, 3, 7, 0], 0),
   ([0, 0, 0, 0], 1), ([0, 1, 0, 0], 1), ([7, 4, 4, 3], 1)]

/-- All conformance vectors with expected values. -/
def vectors : List Vector :=
  roundVectors.map (fun (i, e) => ⟨"roundRecLen", i, e⟩) ++
  spaceVectors.map (fun (i, e) =>
    match i with
    | [mask, np, c, p, ow] => ⟨"hasSpace", i, e⟩
    | _ => ⟨"hasSpace", i, e⟩) ++
  wakeVectors.map (fun (i, e) => ⟨"commitWakeup", i, e⟩)

/-- Evaluate the model for a vector's function. -/
def modelResult (v : Vector) : Option Nat :=
  match v.fn, v.inputs with
  | "roundRecLen", [a] => some (roundRecLen a)
  | "hasSpace", [mask, np, c, p, ow] => some (if hasSpace mask np c p (ow == 1) then 1 else 0)
  | "commitWakeup", [mask, consPos, recPos, flags] =>
      some (if commitWakeup flags recPos (consPos % (mask + 1)) then 1 else 0)
  | _, _ => none

/-- Every vector agrees with the verified model. -/
theorem vectors_check : vectors.all (fun v => modelResult v == some v.expected) = true := by
  decide +kernel

/-- A vector agrees iff its model result is the expected value. -/
theorem vector_agrees {v : Vector} (hv : v ∈ vectors) :
    modelResult v = some v.expected := by
  have hall := vectors_check
  simp only [List.all_eq_true] at hall
  exact beq_iff_eq.1 (hall v hv)

/-- JSON encoding of the vectors (stable field order, deterministic). -/
def vectorsJson : List Json :=
  vectors.map fun v => Json.mkObj [
    ("fn", Json.str v.fn),
    ("inputs", Json.arr (v.inputs.map (fun n => Json.num (JsonNumber.fromNat n)) |>.toArray)),
    ("expected", Json.num (JsonNumber.fromNat v.expected))]

/-- JSON array text (uncompressed pretty print is deterministic). -/
def vectorsJsonText : String := Json.arr vectorsJson.toArray |>.compress

end Klean.Conformance
