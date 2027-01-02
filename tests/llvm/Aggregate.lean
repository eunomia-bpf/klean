import Solver.Llvm.Poison

open Klean.Llvm

/- Build a two-field result, then read a member back. -/
def pack : Fn :=
  { name := "pack", params := [("x", .i 64)], ret := .i 64,
    blocks := [{ label := "entry",
                 body := [⟨some "s", .insertvalue .undef (.reg "x") 0⟩,
                          ⟨some "v", .extractvalue (.reg "s") 0⟩],
                 term := .ret (some (.reg "v")) }] }

/- The member is not tracked: the choices decide it, whatever was inserted. -/
example : runEntryValue pack 1 [5] { mem := Mem.empty, choices := fun _ => 14 } =
    some (.word 7) := rfl
example : runEntryValue pack 1 [5] { mem := Mem.empty, choices := fun _ => 1 } =
    some .poison := rfl

/- Every word and poison is a possible member. -/
example (x : Scalar) : ∃ k, Scalar.ofChoice k = x := Scalar.ofChoice_surjective x

/- A checked pair keeps both fields and consumes no choice. -/
example : (applyInstr (({ mem := Mem.empty } : Rt).setPair "p" (.word 3, .word 1))
    (some "v") (.extractvalue (.reg "p") 1)).map (fun r => (r.get "v", r.cursor)) =
    some (some (.word 1), 0) := rfl
