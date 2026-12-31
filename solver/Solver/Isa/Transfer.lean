import Solver.Isa.X86

/-! Single-step control transfers in long mode. A call only establishes
the transition to the linked entry. Return and callee effects remain separate. -/
namespace Klean.Isa.Transfer
open _root_.X86

theorem directCall (s : Cpu) (d : Val) (live : s.ms = none) :
    let ret := s.rip + 5
    let target := ret + d
    step ⟨.call (.rel d), 5⟩ s =
      if canonical target then
        { s with
          rip := target
          regs := s.regs.set .rsp (s.regs.get .rsp - 8)
          mem := s.mem.writeSize .q (s.regs.get .rsp - 8) ret }
      else s.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)") := by
  simp [step, Cpu.stopped, live, Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem]
  <;> rfl

theorem jump (s : Cpu) (d : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.jmp (.rel d), len⟩ s = s.setRipChecked (s.rip + BitVec.ofNat 64 len + d) := by
  simp [step, Cpu.stopped, live]

theorem conditional (s : Cpu) (c : Cc) (d : Val) (len : Nat) (live : s.ms = none) :
    let next := s.rip + BitVec.ofNat 64 len
    step ⟨.jcc c d, len⟩ s =
      if c.eval s.flags then s.setRipChecked (next + d) else s.setRip next := by
  simp [step, Cpu.stopped, live]

theorem trap (s : Cpu) (live : s.ms = none) :
    step ⟨.ud2, 2⟩ s = s.halt (.byDesign "ud2: #UD is the instruction's meaning") := by
  simp [step, Cpu.stopped, live]

/-- Empty register templates keep the input value, including a tied output.
No claim is made about reordering by the compiler. -/
theorem emptyRegister (s : Cpu) (r : GPR) (width : Size) (input : Val)
    (bound : s.getReg width r = input) :
    run [] s = s ∧ (run [] s).getReg width r = input := ⟨rfl, bound⟩

end Klean.Isa.Transfer
