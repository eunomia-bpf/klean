import Arm.Exec

/-!
Instance of the refinement shape for the real `LNSym` ARM64 model
(`leanprover/LNSym`, `Arm.Exec`, `Arm.Decode`): `stepi` decodes the fetched
32-bit instruction with `decode_raw_inst` and executes it with `exec_inst`;
`run` iterates `stepi`.
-/
namespace Klean.Isa.Arm

/-- Zero steps leave the state unchanged. -/
theorem run_zero (s : ArmState) : run 0 s = s := rfl

/-- Initial PC of the default ARM state is 0. -/
theorem pc_default : read_base_pc ArmState.default = 0#64 := rfl

/-- One decode/execute step of an error-free state with a fetched, decodable
instruction: `stepi` equals `exec_inst` on the decoded instruction. -/
theorem stepi_decode {s : ArmState} {raw : BitVec 32} {ai : ArmInst}
    (herr : read_err s = StateError.None)
    (hfetch : fetch_inst (read_pc s) s = some raw)
    (hdec : decode_raw_inst raw = some ai) :
    stepi s = exec_inst ai s := by
  rw [show stepi s = (let err := read_err s; match err with
    | StateError.None =>
      let pc := read_pc s
      let raw_inst := fetch_inst pc s
      match raw_inst with
      | none => write_err (StateError.NotFound s!"No instruction found at PC {pc}!") s
      | some i =>
        match decode_raw_inst i with
        | none => write_err (StateError.Unimplemented s!"Could not decode instruction {i} at PC {pc}!") s
        | some arm_inst => exec_inst arm_inst s
    | _ => s) from rfl]
  rw [herr]
  simp only [hfetch, hdec]

/-- One `run` step is `stepi`. -/
theorem run_succ (n : Nat) (s : ArmState) : run (n + 1) s = run n (stepi s) := rfl

/-- Every state satisfies all invariants preserved by one step after `n`
steps. -/
theorem run_invariant (I : ArmState → Prop)
    (hstep : ∀ s, I s → I (stepi s)) :
    ∀ (n : Nat) (s : ArmState), I s → I (run n s) := by
  intro n
  induction n with
  | zero => intro s h; exact h
  | succ n ih => intro s h; exact ih (stepi s) (hstep s h)

/-- `stepi` and `run` commute: stepping a run equals running from a step. -/
theorem run_stepi_comm (n : Nat) (s : ArmState) :
    run n (stepi s) = stepi (run n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [run_succ, run_succ, ih, ih]

/-- `run` composes: `n + m` steps are `n` steps, then `m` steps. -/
theorem run_add (n m : Nat) (s : ArmState) : run (n + m) s = run m (run n s) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih =>
      rw [show n + (m + 1) = n + m + 1 from by omega, run_succ]
      rw [ih, run_stepi_comm n s, run_succ]

/-- An error `StateError` other than `None` is absorbing for `run`. -/
theorem run_error_stuck {s : ArmState} {e : StateError} (h : read_err s = e)
    (hne : e ≠ StateError.None) (n : Nat) : run n s = s := by
  cases n with
  | zero => rfl
  | succ n =>
      have hstep : stepi s = s := by
        unfold stepi
        rw [h]
        rcases e with _ | _ | _ <;> simp_all
      rw [run_succ, hstep]
      exact run_error_stuck h hne n

end Klean.Isa.Arm
