import Solver.Llvm.ReducedProduct
import Solver.Llvm.Symbolic

/-! Branch, switch and select selectors are read at the width of the
terminator or instruction. Entry arguments are stored unmasked, so a
register holding `2` must act as the i1 value `0`, as the literal does. -/

open Klean.Llvm

private def branch : Fn :=
  { name := "branch", params := [("c", .i 1)], ret := .i 32,
    blocks := [⟨"entry", [], .cbr (.reg "c") "yes" "no"⟩,
      ⟨"yes", [], .ret (some (.int 32 7))⟩, ⟨"no", [], .ret (some (.int 32 9))⟩] }

private def choose : Fn :=
  { name := "choose", params := [("c", .i 1)], ret := .i 32,
    blocks := [⟨"entry", [⟨some "v", .select (.reg "c") (.i 32) (.int 32 7) (.int 32 9)⟩],
      .ret (some (.reg "v"))⟩] }

private def dispatch : Fn :=
  { name := "dispatch", params := [("n", .i 64)], ret := .i 32,
    blocks := [⟨"entry", [], .switch (.reg "n") "other" [⟨2, "two"⟩]⟩,
      ⟨"two", [], .ret (some (.int 32 7))⟩, ⟨"other", [], .ret (some (.int 32 9))⟩] }

/-- Concrete replay and the symbolic summary give the same result. -/
private def gives (f : Fn) (arg result : Nat) : Bool :=
  runEntryValue f 4 [arg] == some (.word result) &&
  ((Symbolic.summarize f 4 (fun _ : Unit => [arg]) (fun _ => { mem := Mem.empty })).eval ()
    |>.map (·.2)) == some (.word result)

#guard gives branch 0 9
#guard gives branch 1 7
#guard gives branch 2 9
#guard gives branch 3 7
#guard gives choose 0 9
#guard gives choose 1 7
#guard gives choose 2 9
#guard gives choose 3 7
#guard gives dispatch 2 7
#guard gives dispatch (2 ^ 64 + 2) 7
#guard gives dispatch 3 9

-- A poison or unbound selector still has no successor.
#guard (finish { mem := Mem.empty } (.i 32) (.cbr .poison "yes" "no")).isNone
#guard (finish { mem := Mem.empty } (.i 32) (.cbr (.reg "missing") "yes" "no")).isNone
#guard (finish { mem := Mem.empty } (.i 32) (.switch .poison "d" [])).isNone
#guard (finish { mem := Mem.empty } (.i 32) (.switch (.reg "missing") "d" [])).isNone

-- A known selector of `2` skips the true arm, not the false one.
#guard Reduced.skips (some (some ⟨2, 2⟩)) true
#guard !Reduced.skips (some (some ⟨2, 2⟩)) false
