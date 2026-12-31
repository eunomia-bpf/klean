import Bpf.Semantics

/-!
Real `bpflean` bridge: instantiates `Bpf.Oracle` with a verified helper
service and exposes reusable executor-refinement lemmas.
-/
namespace Klean.BpfLeanReal

open Bpf Bpf.Semantics

/-- An oracle whose `helper` is total and returns a fixed value while
preserving memory. -/
def constOracle (v : Word) : Oracle where
  helper := fun _ _ _ m => some (v, m)

theorem constOracle_total (v : Word) (k : HelperKind) (id : Int32)
    (rs : RegFile) (m : Memory) :
    (constOracle v).helper k id rs m = some (v, m) := rfl

theorem constOracle_mem (v : Word) (k : HelperKind) (id : Int32)
    (rs : RegFile) (m : Memory) :
    ((constOracle v).helper k id rs m).map Prod.snd = some m := by
  simp [constOracle]

/-- A helper call through `bpflean`'s `step` sets `r0` to the returned word
and preserves the fault flag when the helper returns. -/
theorem step_callHelper_ok (v : Word) (s : State) (k : HelperKind) (id : Int32) :
    (step (constOracle v) s (.callHelper k id)).fault = s.fault ∧
    (step (constOracle v) s (.callHelper k id)).regs .r0 = v := by
  constructor
  · simp [step, constOracle, write]
  · simp [step, constOracle, write, RegFile.set]

/-- `bpflean` host endianness matches the verified little-endian assumption. -/
theorem constOracle_host : (constOracle 0).host = .little := rfl

/-- A `ja` branch by offset `off` sets `pc` to `s.pc + 1 + off` when
non-negative. -/
theorem ja_branch (s : State) (off : Int16)
    (h : 0 ≤ (s.pc : Int) + 1 + off.toInt) :
    (branch s off.toInt).pc = (((s.pc : Int) + 1 + off.toInt).toNat) ∧
      (branch s off.toInt).fault = s.fault := by
  unfold branch
  rw [if_neg (by omega)]
  exact ⟨rfl, rfl⟩

/-- `exit` halts a program with an empty call frame stack. -/
theorem exit_halts (o : Oracle) (s : State) (h : s.frames = []) :
    (step o s .exit).halted = true ∧ (step o s .exit).fault = s.fault := by
  simp [step, h]

/-- A `.ja` instruction branches and does not touch registers or memory. -/
theorem ja_step (o : Oracle) (s : State) (off : Int16) :
    (step o s (.ja off)).regs = s.regs ∧ (step o s (.ja off)).mem = s.mem := by
  simp only [step, branch]
  split <;> simp

/-- `run` with zero steps is the identity. -/
theorem run_zero (o : Oracle) (bytes : ByteArray) (s : State) :
    run o bytes 0 s = s := rfl

/-- `run` with a successor step unpacks into `stepProgram` (or stops when
already stopped). -/
theorem run_succ (o : Oracle) (bytes : ByteArray) (n : Nat) (s : State) :
    run o bytes (n + 1) s =
      if stopped s then s else run o bytes n (stepProgram o bytes s) := rfl

/-- A stopped state is unchanged by `stepProgram` and by `run`. -/
theorem stepProgram_stopped (o : Oracle) (bytes : ByteArray) (s : State)
    (h : stopped s = true) : stepProgram o bytes s = s := by
  simp [stepProgram, h]

theorem run_stopped (o : Oracle) (bytes : ByteArray) (n : Nat) (s : State)
    (h : stopped s = true) : run o bytes n s = s := by
  cases n with
  | zero => rfl
  | succ n =>
      rw [run_succ, if_pos h]
/-- `stepProgram` preserves the stopped flag. -/
theorem run_stopped_preserves (o : Oracle) (bytes : ByteArray) (n : Nat) (s : State)
    (h : stopped s = true) : stopped (run o bytes n s) = true := by
  rw [run_stopped o bytes n s h]; exact h

/-- One `run` step is `stepProgram` when not stopped, and leaves a stopped
state alone. -/
theorem run_one (o : Oracle) (bytes : ByteArray) (s : State) :
    run o bytes 1 s = if stopped s then s else stepProgram o bytes s := by
  by_cases hs : stopped s = true
  · rw [if_pos hs]
    exact run_stopped o bytes 1 s hs
  · rw [if_neg (show ¬ stopped s = true from hs), run_succ, if_neg (show ¬ stopped s = true from hs)]
    rfl

/-- Shifting one step: `n + 1` steps equal one step, then `n` steps. -/
theorem run_shift (o : Oracle) (bytes : ByteArray) (n : Nat) (s : State) :
    run o bytes (n + 1) s = run o bytes n (run o bytes 1 s) := by
  by_cases hs : stopped s = true
  · rw [run_stopped o bytes (n + 1) s hs, run_stopped o bytes 1 s hs,
      run_stopped o bytes n s hs]
  · rw [run_succ, if_neg (show ¬ stopped s = true from hs)]
    rw [run_one, if_neg (show ¬ stopped s = true from hs)]

/-- A stopped state is fixed by `run` from any start. -/
theorem run_stopped_of (o : Oracle) (bytes : ByteArray) (n : Nat) (s : State)
    (h : stopped s = true) : run o bytes n s = s :=
  run_stopped o bytes n s h

/-- Composing runs: `n + m` steps equal `m` steps after `n` steps. -/
theorem run_add (o : Oracle) (bytes : ByteArray) (n m : Nat) (s : State) :
    run o bytes (n + m) s = run o bytes m (run o bytes n s) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
      rw [show n + 1 + m = (n + m) + 1 from by omega, run_shift o bytes (n + m) s]
      rw [run_shift o bytes n s]
      exact ih (run o bytes 1 s)

/-- `step` does not change the frame list for ALU instructions. -/
theorem step_frames_alu (o : Oracle) (s : State) (w : Width) (op : AluOp) (d : Reg)
    (src : Src) : (step o s (.alu w op d src)).frames = s.frames := by
  simp [step, write]

end Klean.BpfLeanReal
