import Solver.Isa.PlatformRegister

/-! Regression for register instructions with explicit fault gates and
processor responses. Each negative case alters one precondition or byte. -/
open Solver.Core Solver.Machine.Arch.X86 Solver.Machine.Arch.X86.PlatformRegister

private def state (cr4 : X86.Val) (mode : Mode) (rcx : X86.Val) : State :=
  let cpu : X86.Cpu := {}
  ⟨{ cpu.setReg .q .rcx rcx with fsBase := 0x1000, gsBase := 0x2000 },
    mode, fun k => if k = .cr4 then cr4 else 0, fun _ => 0, 512, true, []⟩

private def on : X86.Val := (1 <<< 16) ||| (1 <<< 18)

-- Feature gates.
example : ready .xgetbv (state on .kernel 0) = true := by decide +kernel
example : ready .xgetbv (state 0 .kernel 0) = false := by decide +kernel
example : ready .rdfsbase (state on .user 0) = true := by decide +kernel
example : ready .rdgsbase (state (1 <<< 18) .kernel 0) = false := by decide +kernel
-- UMIP blocks STR outside the kernel only.
example : ready .str (state (1 <<< 11) .user 0) = false := by decide +kernel
example : ready .str (state (1 <<< 11) .kernel 0) = true := by decide +kernel
-- A base write needs a canonical address at the selected width.
example : ready .wrfsbase (state on .kernel 0xffff800000000000) = true := by decide +kernel
example : ready .wrfsbase (state on .kernel 0x0000800000000000) = false := by decide +kernel
example : ready .wrgsbase (state (on ||| (1 <<< 12)) .kernel 0x0000800000000000) = true := by
  decide +kernel

-- Register results.
example : (finish .rdfsbase (state on .kernel 7) none).isa.regs.get .rcx = 0x1000 := by
  decide +kernel
example : (finish .rdgsbase (state on .kernel 7) none).isa.regs.get .rcx = 0x2000 := by
  decide +kernel
example : (finish .wrgsbase (state on .kernel 7) none).isa.gsBase = 7 := by decide +kernel
example : (finish .str (state on .kernel 7) (some 0x123450040)).isa.regs.get .rcx = 0x40 := by
  decide +kernel
example : let b := finish .xgetbv (state on .kernel 0) (some 0x500000007)
    b.isa.regs.get .rax = 7 ∧ b.isa.regs.get .rdx = 5 := by decide +kernel
example : let b := finish .rdrand (state on .kernel 7) none
    b.isa.regs.get .rcx = 0 ∧ b.isa.flags.cf = false := by decide +kernel
example : let b := finish .rdseed (state on .kernel 7) (some 9)
    b.isa.regs.get .rcx = 9 ∧ b.isa.flags.cf = true := by decide +kernel

-- A selector read keeps sixteen bits of the response and needs one.
example : (finish (.readSegment .ds) (state on .kernel 7) (some 0x12345002b)).isa.regs.get .rcx
    = 0x2b := by decide +kernel
example (src : Source) (i : CpuId) (a : State) :
    ¬ accepts src i (.readSegment .gs) a none := fun h => by simpa using h.2.1

-- A deterministic instruction accepts no response.
example (src : Source) (i : CpuId) (a : State) :
    ¬ accepts src i .rdfsbase a (some 1) := fun h => by simpa using h.2
example (src : Source) (i : CpuId) (a : State) :
    ¬ accepts src i .xgetbv a none := fun h => by simpa using h.2.1

-- The public certificate pins every encoding.
example : ¬ Solver.Isa.PlatformRegister.Effect .serialize [0x0f, 0x01, 0xe9] := fun h => by
  exact absurd h.1 (by decide +kernel)
example : ¬ Solver.Isa.PlatformRegister.Effect (.readSegment .es)
    (Op.readSegment .ds).bytes := fun h => by
  exact absurd h.1 (by decide +kernel)
example : ¬ Solver.Isa.PlatformRegister.Effect .rdrand Op.rdseed.bytes := fun h => by
  exact absurd h.1 (by decide +kernel)
