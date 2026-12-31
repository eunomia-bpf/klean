import X86.Semantics

/-!
Instance of the refinement shape for the real `x86lean` model
(`jyh/x86lean`, `X86.Semantics`): `step` on a decoded instruction and `run`
over an instruction list.
-/
namespace Klean.Isa.X86

open _root_.X86

/-- A `nop` advances RIP by its encoded length when the model is not stopped. -/
theorem nop_step (s : Cpu) (h : _root_.X86.Cpu.stopped s = false) :
    (_root_.X86.step (Instr.mk (Op.nop none) 1) s).rip = s.rip + 1 := by
  simp [_root_.X86.step, h]

/-- Running an empty program is the identity. -/
theorem run_nil (s : Cpu) : _root_.X86.run [] s = s := rfl

/-- A stopped model is unchanged by any instruction. -/
theorem step_stopped (i : Instr) (s : Cpu) (h : _root_.X86.Cpu.stopped s = true) :
    _root_.X86.step i s = s := by
  simp [_root_.X86.step, h]

/-- `run` over a list is a left fold of `step`. -/
theorem run_append (p q : List Instr) (s : Cpu) :
    _root_.X86.run (p ++ q) s = _root_.X86.run q (_root_.X86.run p s) := by
  simp [_root_.X86.run, List.foldl_append]

/-- Any property preserved by one `step` holds after `run` of any list. -/
theorem run_invariant (I : Cpu → Prop) (p : List Instr)
    (hstep : ∀ i s, I s → I (_root_.X86.step i s)) (s : Cpu) (h : I s) :
    I (_root_.X86.run p s) := by
  induction p generalizing s with
  | nil => exact h
  | cons i is ih =>
      exact ih (_root_.X86.step i s) (hstep i s h)

/-- A stopped state stays stopped under `run`. -/
theorem run_stopped (p : List Instr) (s : Cpu) (h : _root_.X86.Cpu.stopped s = true) :
    _root_.X86.run p s = s := by
  induction p generalizing s with
  | nil => rfl
  | cons i is ih =>
      rw [_root_.X86.run_cons, step_stopped i s h]
      exact ih s h

/-- Stopping is preserved by `run`. -/
theorem run_stopped_preserves (p : List Instr) (s : Cpu)
    (h : _root_.X86.Cpu.stopped s = true) :
    _root_.X86.Cpu.stopped (_root_.X86.run p s) = true := by
  rw [run_stopped p s h]; exact h

end Klean.Isa.X86
