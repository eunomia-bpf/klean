import X86.Semantics

/-!
Instance of the refinement shape for the real `x86lean` model
(`jyh/x86lean`, `X86.Semantics`): `X86.step` on a decoded instruction and
`X86.run` over an instruction list.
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

end Klean.Isa.X86
