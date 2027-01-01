import Solver.Llvm.Symbolic.Ram

open Klean.Llvm

private def compareNull (v : Val) : Fn :=
  { name := "f", params := [], ret := .i 1, blocks := [
    { label := "entry", body := [
        ⟨some "a", .alloca (.i 8) none⟩,
        ⟨some "s", .alloca .ptr none⟩,
        ⟨none, .store .ptr (.reg "s") v 8⟩,
        ⟨some "q", .load .ptr (.reg "s") 8⟩,
        ⟨some "z", .icmp .eq .ptr (.reg "q") .null⟩],
      term := .ret (some (.reg "z")) }] }

example : runEntryValue (compareNull (.reg "a")) 2 [] = some (.word 0) := rfl
example : runEntryValue (compareNull (.glob "g")) 2 [] = some (.word 0) := rfl
example : runEntryValue (compareNull .null) 2 [] = some (.word 1) := rfl
example : runEntryValue (compareNull .poison) 2 [] = some .poison := rfl

-- The same body now runs through the private path used by local_path.
example : Effect.runLocal (compareNull (.reg "a")) 2
    { mem := Mem.empty, privateBlocks := [1, 2] } = some (.word 0) := rfl

private def reload (writes : List Stmt) (ty : Ty := .ptr) (offset : Nat := 0) :
    Option Scalar := do
  let r : Rt := {
    mem := (Mem.empty.alloc 16).1, privateBlocks := [1],
    args := [ptrOf 1 0, ptrOf 1 8, ptrOf 1 7, ptrOf 1 offset] }
  let r ← Effect.runInternal r ([⟨none, .store .ptr (.arg 0) (.arg 2) 1⟩] ++ writes ++
    [⟨some "v", .load ty (.arg 3) 1⟩])
  r.get "v"

-- Adjacent copies of the same pointer cannot be spliced together.
private def adjacent : List Stmt := [⟨none, .store .ptr (.arg 1) (.arg 2) 1⟩]
example : reload adjacent = some (.word (ptrOf 1 7)) := rfl
example : reload adjacent .ptr 1 = none := rfl
example : reload [] (.i 64) = none := rfl
example : reload [⟨none, .store (.i 8) (.arg 2) (.int 8 0) 1⟩] = none := rfl
example : reload [⟨none, .store (.i 64) (.arg 0) (.int 64 0) 1⟩] = some (.word 0) := rfl

private def shared (x : Word) : Effect.Outcome :=
  let f := compareNull .null
  let st : Stmt := ⟨none, .store .ptr (.arg 0) (.arg 1) 1⟩
  Effect.next (fun _ _ _ => some 0)
    ⟨f, { label := "entry", body := [st], term := .ret none }, { mem := Mem.empty, args := [0, x] }⟩

#guard match shared (ptrOf 1 7) with | .vis (.fault _) _ => true | _ => false
#guard match shared 7 with | .vis (.store _ _ _ 7 _) _ => true | _ => false
