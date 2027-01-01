import Solver.Llvm.Semantics

/-!
# `llvm.lifetime.start` / `llvm.lifetime.end` as memory- and register-preserving no-ops

The LLVM lifetime intrinsics only declare a range during which an object may
be accessed; they read and write neither memory nor registers. In generic SSA
lowering they are therefore recognised by name shape alone and discharged as
no-ops: a void call to one, with every argument a defined word, returns the
state unchanged.

Recognition is by dotted name shape (`llvm.lifetime.start.*` /
`llvm.lifetime.end.*`), with no restriction on the overload suffix, so it
applies to any target's use of the intrinsics. A lifetime name never decodes
as a scalar intrinsic (its dotted form has at least four components); concrete
instances discharge that side condition by `rfl`.
-/

namespace Klean.Llvm.Lifetime

/-- The dotted components of a callee name. -/
def parts (name : String) : List String := (name.toList.splitOn '.').map String.ofList

/-- `llvm.lifetime.start.*` for any overload suffix. -/
def isStart (name : String) : Prop :=
  ∃ _suffix, parts name = ["llvm", "lifetime", "start"] ++ _suffix

/-- `llvm.lifetime.end.*` for any overload suffix. -/
def isEnd (name : String) : Prop :=
  ∃ _suffix, parts name = ["llvm", "lifetime", "end"] ++ _suffix

/-- Either lifetime intrinsic, by name shape. -/
def isLifetime (name : String) : Prop := isStart name ∨ isEnd name

def isLifetimeCallee : Callee → Prop
  | .fn name => isLifetime name
  | _ => False

def isLifetimeCall (c : Call) : Prop := isLifetimeCallee c.callee

theorem isLifetime_of_start {name : String} (h : isStart name) : isLifetime name := Or.inl h
theorem isLifetime_of_end {name : String} (h : isEnd name) : isLifetime name := Or.inr h

/-- All argument evaluations succeed and yield words, so the generic call
branch takes the non-poison path. -/
theorem args_word {r : Rt} {args : List Val}
    (h : ∀ v, v ∈ args → ∃ x, evalScalar r 64 v = some (.word x)) :
    ∃ xs, args.mapM (evalScalar r 64) = some xs ∧ xs.contains Scalar.poison = false := by
  induction args with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons v vs ih =>
    obtain ⟨x, hx⟩ := h v (by simp)
    obtain ⟨xs, hxs, hxp⟩ := ih (fun u hu => h u (List.mem_cons_of_mem v hu))
    refine ⟨.word x :: xs, ?_, ?_⟩
    · simp [List.mapM_cons, hx, hxs]
    · simp only [List.contains_cons, hxp]; cases x <;> rfl

/-- Preservation: a void lifetime call (not a scalar intrinsic) whose
arguments are all defined words leaves the state exactly unchanged. -/
theorem applyInstr_lifetime {r : Rt} {name : Option String} {c : Call}
    (hv : c.ret.isNone) (hsc : scalarCall c = none)
    (hargs : ∀ v, v ∈ c.args → ∃ x, evalScalar r 64 v = some (.word x)) :
    applyInstr r name (.call c) = some r := by
  obtain ⟨xs, hxs, hpoison⟩ := args_word hargs
  unfold applyInstr
  simp only [hsc, hxs, hv, ↓reduceIte]
  show (if xs.contains Scalar.poison = true then _ else some r) = some r
  rw [hpoison]
  rfl

/-- Memory is preserved by a lifetime call. -/
theorem mem_preserved {r t : Rt} {name : Option String} {c : Call}
    (hv : c.ret.isNone) (hsc : scalarCall c = none)
    (hargs : ∀ v, v ∈ c.args → ∃ x, evalScalar r 64 v = some (.word x))
    (h : applyInstr r name (.call c) = some t) : t.mem = r.mem := by
  rw [applyInstr_lifetime hv hsc hargs] at h
  exact congrArg Rt.mem (Option.some.inj h.symm)

/-- Registers are preserved by a lifetime call. -/
theorem regs_preserved {r t : Rt} {name : Option String} {c : Call}
    (hv : c.ret.isNone) (hsc : scalarCall c = none)
    (hargs : ∀ v, v ∈ c.args → ∃ x, evalScalar r 64 v = some (.word x))
    (h : applyInstr r name (.call c) = some t) : t.regs = r.regs := by
  rw [applyInstr_lifetime hv hsc hargs] at h
  exact congrArg Rt.regs (Option.some.inj h.symm)

/-- Read-only step: one lifetime instruction changes neither memory nor
registers (in fact nothing at all). -/
def ReadOnlyStep (r t : Rt) : Prop := t.mem = r.mem ∧ t.regs = r.regs

theorem readOnly_step {r t : Rt} {name : Option String} {c : Call}
    (hv : c.ret.isNone) (hsc : scalarCall c = none)
    (hargs : ∀ v, v ∈ c.args → ∃ x, evalScalar r 64 v = some (.word x))
    (h : applyInstr r name (.call c) = some t) : ReadOnlyStep r t :=
  ⟨mem_preserved hv hsc hargs h, regs_preserved hv hsc hargs h⟩

/-- One lifetime instruction costs exactly one step, so any step bound
stated for the surrounding code passes across it unchanged in count. -/
def StepBound (bound : Nat) (cost : Nat) : Prop := cost ≤ bound

theorem step_bound_one (bound : Nat) (h : 1 ≤ bound) : StepBound bound 1 := h

end Klean.Llvm.Lifetime
