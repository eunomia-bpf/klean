import Solver.Llvm.ReducedProduct

/-! A composed call returns with the response its types call for, so the
caller's code after a `void` call is part of the composed execution. -/
open Klean.Llvm Klean.Llvm.Effect Klean.Llvm.Reduced

private def callee (ret : Ty) (v : Option Val) : Row :=
  ⟨{ name := "leaf", params := [], ret, blocks := [⟨"entry", [], .ret v⟩] }, [], 0, none, false⟩

/-- Branch on the result when there is one, then return a word of its own. -/
private def caller (result : Option String) (ret : Option Ty) (c : Val) : Fn :=
  { name := "root", params := [], ret := .i 8,
    blocks := [⟨"entry", [⟨result, .call { callee := .fn "leaf", args := [], ret }⟩],
        .cbr c "yes" "no"⟩,
      ⟨"yes", [], .ret (some (.int 8 1))⟩, ⟨"no", [], .ret (some (.int 8 7))⟩] }

private def root (fn : Fn) : Row := ⟨fn, [], 1, none, false⟩

private def start (fn : Fn) : Frame :=
  ⟨fn, fn.blocks.headD default, { mem := Mem.empty }⟩

private def resolve : Resolve := fun _ _ _ => none

private theorem leafHalts (ret : Ty) (v : Option Val) (x : Scalar) (imports : Imports) (table : Table)
    (done : next resolve (start (callee ret v).fn) = .ret x) :
    Execution table imports (callee ret v).fn 1 (.halted x) :=
  .ret (resolve := resolve) (.start ⟨[], { mem := Mem.empty }, rfl, rfl⟩) done

/-- The caller passes its call, takes the branch and halts with its word. -/
private def Returns (table : Table) (fn : Fn) (w : Word) : Prop :=
  ∃ n, Prefix table fn n (.halted (.word w))

example : Returns [root (caller none none (.int 1 0)), callee .void none]
    (caller none none (.int 1 0)) 7 := by
  have begin : Prefix [root (caller none none (.int 1 0)), callee .void none]
      (caller none none (.int 1 0)) 0 (.running (start (caller none none (.int 1 0)))) :=
    .start ⟨[], { mem := Mem.empty }, rfl, rfl⟩
  have returned := Execution.call (resolve := resolve) (res := .unit) begin rfl rfl
    (leafHalts .void none (.word 0) noImports _ rfl) rfl
  exact ⟨_, .ret (resolve := resolve) (.tau (resolve := resolve) returned rfl) rfl⟩

/-- The frontend's spelling of a discarded `void` result still returns. -/
example : Returns [root (caller none (some (.i 64)) (.int 1 0)), callee .void none]
    (caller none (some (.i 64)) (.int 1 0)) 7 := by
  have begin : Prefix [root (caller none (some (.i 64)) (.int 1 0)), callee .void none]
      (caller none (some (.i 64)) (.int 1 0)) 0
      (.running (start (caller none (some (.i 64)) (.int 1 0)))) :=
    .start ⟨[], { mem := Mem.empty }, rfl, rfl⟩
  have returned := Execution.call (resolve := resolve) (res := .word 0) begin rfl rfl
    (leafHalts .void none (.word 0) noImports _ rfl) rfl
  exact ⟨_, .ret (resolve := resolve) (.tau (resolve := resolve) returned rfl) rfl⟩

/-- A scalar zero is a word, not a `void` return. -/
example : Returns [root (caller (some "x") (some (.i 8)) (.reg "x")), callee (.i 8) (some (.int 8 0))]
    (caller (some "x") (some (.i 8)) (.reg "x")) 7 := by
  have begin : Prefix
      [root (caller (some "x") (some (.i 8)) (.reg "x")), callee (.i 8) (some (.int 8 0))]
      (caller (some "x") (some (.i 8)) (.reg "x")) 0
      (.running (start (caller (some "x") (some (.i 8)) (.reg "x")))) :=
    .start ⟨[], { mem := Mem.empty }, rfl, rfl⟩
  have returned := Execution.call (resolve := resolve) (res := .word 0) begin rfl rfl
    (leafHalts (.i 8) (some (.int 8 0)) (.word 0) noImports _ rfl) rfl
  exact ⟨_, .ret (resolve := resolve) (.tau (resolve := resolve) returned rfl) rfl⟩

/-! Mismatched signatures supply no response, to bodies and imports alike. -/
private def site (result : Option String) (ret : Option Ty) : Frame :=
  start (caller result ret (.int 1 0))

example : answer .void (site (some "x") (some (.i 8))) (.word 0) = none := rfl
example : answer .void (site (some "x") (some (.i 64))) (.word 0) = none := rfl
example : answer (.i 8) (site none none) (.word 0) = none := rfl
example : answer (.i 8) (site (some "x") (some (.i 32))) (.word 0) = none := rfl
example : answer (.i 32) (site (some "x") (some (.i 64))) (.word 0) = none := rfl
example : answer .ptr (site (some "x") (some (.i 64))) (.word 0) = some (.word 0) := rfl
example : answer (.i 8) (site (some "x") (some (.i 8))) .poison = some .poison := rfl
