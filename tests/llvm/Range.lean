import Solver.Llvm.Range

/-! Automatic range certificates. Every accepted function is checked for all
arguments and any number of iterations; the rejected ones have a failing
input. -/
open Klean.Llvm Klean.Llvm.Effect Klean.Llvm.Range

private def bin (name : String) (op : BinOp) (x y : Val) (fl : Flags := {}) : Stmt :=
  ⟨some name, .binop op fl 32 x y⟩

private def lit (v : Int) : Val := .int 32 v

/-- `for (i = 0; i < n; i++) acc = (acc / (i | 1)) ^ (1 << (i & 31));` -/
private def mix : Fn :=
  { name := "mix", params := [("n", .i 32)], ret := .i 32, blocks :=
    [⟨"entry", [], .br "head"⟩,
     ⟨"head", [⟨some "i", .phi (.i 32) [(lit 0, "entry"), (.reg "next", "body")]⟩,
        ⟨some "acc", .phi (.i 32) [(lit 7, "entry"), (.reg "mixed", "body")]⟩,
        ⟨some "c", .icmp .ult 32 (.reg "i") (.reg "n")⟩],
       .cbr (.reg "c") "body" "done"⟩,
     ⟨"body", [bin "odd" .or (.reg "i") (lit 1),
        bin "q" .udiv (.reg "acc") (.reg "odd"),
        bin "k" .and (.reg "i") (lit 31),
        bin "bit" .shl (lit 1) (.reg "k"),
        bin "mixed" .xor (.reg "q") (.reg "bit"),
        bin "next" .add (.reg "i") (lit 1) { nuw := true }], .br "head"⟩,
     ⟨"done", [], .ret (some (.reg "acc"))⟩] }

/-- The increment cannot wrap only because the loop test bounds `i`. -/
theorem mix_certified : certify mix (anyArgs mix) = true := by decide +kernel

theorem mix_safe (n : Nat) (bound : n < 2 ^ 32) (r : Rt) :
    ∀ dest t, Loop.Reaches mix "entry" (entryState mix [n] r) dest t →
      (Loop.visit mix dest t).isSome = true := by
  refine (certify_sound mix_certified (words := [n]) ?_ r).1.2
  intro i I h
  cases i with
  | zero =>
    cases h
    exact ⟨n, rfl, top_has bound⟩
  | succ i => simp [anyArgs, mix] at h

/-- A shift count is admitted only on the side of the test that bounds it. -/
private def guarded (taken other : String) : Fn :=
  { name := "guarded", params := [("x", .i 32)], ret := .i 32, blocks :=
    [⟨"entry", [⟨some "c", .icmp .ult 32 (.reg "x") (lit 32)⟩],
       .cbr (.reg "c") taken other⟩,
     ⟨"shift", [bin "s" .shl (lit 1) (.reg "x")], .ret (some (.reg "s"))⟩,
     ⟨"zero", [], .ret (some (lit 0))⟩] }

theorem guarded_certified :
    certify (guarded "shift" "zero") (anyArgs (guarded "shift" "zero")) = true := by
  decide +kernel

theorem inverted_rejected :
    certify (guarded "zero" "shift") (anyArgs (guarded "zero" "shift")) = false := by
  decide +kernel

private def unary (body : List Stmt) (result : String) : Fn :=
  { name := "unary", params := [("x", .i 32)], ret := .i 32, blocks :=
    [⟨"entry", body, .ret (some (.reg result))⟩] }

private def divide := unary [bin "q" .udiv (lit 100) (.reg "x")] "q"
private def increment := unary [bin "y" .add (.reg "x") (lit 1) { nsw := true }] "y"

theorem divide_rejected : certify divide (anyArgs divide) = false := by decide +kernel
theorem increment_rejected : certify increment (anyArgs increment) = false := by decide +kernel

/-- A caller that knows a range for an argument can use it. -/
theorem divide_positive : certify divide [⟨1, 9⟩] = true := by decide +kernel
theorem increment_bounded : certify increment [⟨0, 1000⟩] = true := by decide +kernel

/-- A certificate that omits the back edge is not closed. -/
theorem partial_certificate_rejected :
    check mix (anyArgs mix) [(("", "entry"), [("n", top 32)])] = false := by decide +kernel
