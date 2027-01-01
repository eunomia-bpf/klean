import Solver.Llvm.Lifetime

open Klean.Llvm Klean.Llvm.Lifetime

/-- A function that brackets a concrete computation with lifetime
intrinsics. -/
def bracket : Fn :=
  { name := "bracket", params := [("p", .ptr)], ret := .i 32,
    blocks := [{ label := "entry",
                 body := [
                   ⟨none, .call { callee := .fn "llvm.lifetime.start.i64.p0",
                                  args := [.arg 0, .int 64 16], ret := none }⟩,
                   ⟨some "r", .binop .add {} 32 (.int 32 40) (.int 32 2)⟩,
                   ⟨none, .call { callee := .fn "llvm.lifetime.end.i64.p0",
                                  args := [.arg 0, .int 64 16], ret := none }⟩],
                 term := .ret (some (.reg "r")) }] }

/-- The computation passes through both lifetime intrinsics unchanged. -/
example : runEntryValue bracket 1 [16] = some (.word 42) := rfl

/-- `llvm.lifetime.start` and `llvm.lifetime.end` are recognised by shape. -/
example : isStart "llvm.lifetime.start.i64.p0" := ⟨["i64", "p0"], rfl⟩
example : isEnd "llvm.lifetime.end.i64.p0" := ⟨["i64", "p0"], rfl⟩
example : isLifetime "llvm.lifetime.start.i64.p0" :=
  isLifetime_of_start ⟨["i64", "p0"], rfl⟩
example : isLifetime "llvm.lifetime.end.i64.p0" :=
  isLifetime_of_end ⟨["i64", "p0"], rfl⟩

/-- Neither lifetime name decodes as a scalar intrinsic. -/
example : scalarCall { callee := .fn "llvm.lifetime.start.i64.p0", args := [], ret := none } = none :=
  rfl
example : scalarCall { callee := .fn "llvm.lifetime.end.i64.p0", args := [], ret := none } = none :=
  rfl

/-- A lifetime call with defined word arguments leaves the state unchanged,
so `ReadOnlyStep` and a one-step `StepBound` hold across it. -/
example (r : Rt) :
    applyInstr r none (.call { callee := .fn "llvm.lifetime.start.i64.p0", args := [.int 64 16, .int 64 8], ret := none }) = some r := by
  apply applyInstr_lifetime rfl rfl
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩

example (r : Rt) :
    applyInstr r none (.call { callee := .fn "llvm.lifetime.end.i64.p0", args := [.int 64 16, .int 64 8], ret := none }) = some r := by
  apply applyInstr_lifetime rfl rfl
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩

example (r : Rt) (h :
    applyInstr r none (.call { callee := .fn "llvm.lifetime.start.i64.p0", args := [.int 64 16, .int 64 8], ret := none }) = some r) :
    ReadOnlyStep r r ∧ StepBound 1 1 :=
  ⟨readOnly_step rfl rfl (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩) h,
    step_bound_one 1 (Nat.le_refl 1)⟩
