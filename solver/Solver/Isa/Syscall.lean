import Solver.Isa.Jit.Calls

/-! Successful long-mode system transfers. EFER and canonicality guard
retirement. Segment descriptors, fetch permissions, failed transfers and
the implementation of the handler remain platform obligations. -/
namespace Solver.Isa.Syscall
open Solver.Core Solver.Machine.Arch.X86 Solver.Isa.Jit.Continuation _root_.X86 EnvSpec

inductive Direction where
  | enter | leave

def Direction.bytes : Direction → X64.Bytes
  | .enter => [0x0f, 0x05]
  | .leave => [0x48, 0x0f, 0x07]

def Direction.op : Direction → Solver.Machine.Arch.X86.Op
  | .enter => .syscall
  | .leave => .sysret

def Direction.label (dir : Direction) (i : CpuId) (a : State) : Label :=
  match dir with
  | .enter => .vis (.syscallEnter i (a.isa.regs.get .rax).toNat)
  | .leave => .vis (.syscallReturn i)

def Direction.apply : Direction → State → State
  | .enter => syscall
  | .leave => sysret

variable {p : Platform}

def row (p : Platform) (cfg : Config) (dir : Direction) : Row (platform p) where
  ready a := a.isa.stopped = false ∧ X64.fetch a dir.bytes ∧ enabled cfg a dir.op
  label := dir.label
  run := dir.apply
  update := dir.apply
  correct _ _ := rfl

def link (p : Platform) (cfg : Config) : Link (platform p) where
  pc a := a.isa.rip
  call := row p cfg .enter
  exit := row p cfg .leave
  next a := a.isa.rip + 2
  saved a := a.isa.regs.get .rcx
  save _ _ := rfl
  resume _ _ := rfl

/-- A byte-selected transfer is an actual step of the architectural rule. -/
theorem refine (cfg : Config) (dir : Direction) (i : CpuId)
    (c : CpuState (platform p)) (l : Label) (d : CpuState (platform p))
    (h : (row p cfg dir).entry.actual i c l d) :
    rule cfg (fun _ _ op => op = dir.op) i c l d := by
  obtain ⟨ready, rfl, rfl⟩ := h
  exact ⟨dir.op, rfl, ready.2.2, by cases dir <;> rfl⟩

def simulation (p : Platform) (cfg : Config) (dir : Direction) (env : MachineSemantics (platform p)) :
    ForwardSim (CpuRule.interleave (row p cfg dir).entry.actual env)
      (CpuRule.interleave (rule cfg (fun _ _ op => op = dir.op)) env) some :=
  CpuRule.interleaveSim env (refine cfg dir)

/-- No assumption that IF is masked on entry. The mask comes from FMASK.
Only RCX and R11 are overwritten. The architecture does not switch RSP. -/
theorem entry_frame (a : State) :
    let b := syscall a
    b.mode = .kernel ∧ b.isa.rip = a.read .lstar ∧ b.shadow = false ∧
    irqEnabled b = (irqEnabled a && !(a.read .fmask)[9]) ∧
    b.isa.regs.get .rcx = a.isa.rip + 2 ∧
    b.isa.regs.get .r11 = flags a &&& ~~~(0x10000 : Val) ∧
    b.isa.mem = a.isa.mem ∧ b.frames = a.frames ∧ b.cr = a.cr ∧ b.msrFile = a.msrFile ∧
    ∀ r, r ≠ GPR.rcx → r ≠ GPR.r11 → b.isa.regs.get r = a.isa.regs.get r := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp only [syscall, restore, irqEnabled, BitVec.getElem_and, BitVec.getElem_not, flags_if]; simp
  · intro r hc hr
    simp [syscall, restore, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Ne.symm hr, Ne.symm hc]

theorem exit_frame (b : State) :
    let u := sysret b
    u.mode = .user ∧ u.shadow = false ∧ u.isa.rip = b.isa.regs.get .rcx ∧
    deliverable u = (b.isa.regs.get .r11)[9] ∧ u.isa.regs = b.isa.regs ∧
    u.isa.mem = b.isa.mem ∧ u.frames = b.frames := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp [sysret, restore, deliverable, irqEnabled]

def Effect (dir : Direction) (bs : X64.Bytes) : Prop :=
  dir.bytes = bs ∧
  ∀ {P : Platform} (cfg : Config) (i : CpuId) (s : MachineState (platform P)),
    let a : State := (s.cpus i).arch
    a.isa.stopped = false → X64.fetch a bs → enabled cfg a dir.op →
    let t := Link.put (row P cfg dir) i s
    (CpuRule.machine (rule cfg (fun _ _ op => op = dir.op))).step s (dir.label i a) t ∧
    (t.cpus i).arch = dir.apply a ∧ (t.cpus i).control = (s.cpus i).control ∧
    (t.cpus i).tlb = (s.cpus i).tlb ∧ t.irq = s.irq

theorem effect (dir : Direction) {bs : X64.Bytes} (h : dir.bytes = bs) : Effect dir bs := by
  subst bs
  refine ⟨rfl, ?_⟩
  intro P cfg i s a live fetch ok t
  refine ⟨⟨i, _, refine cfg dir i _ _ _ ⟨⟨live, fetch, ok⟩, rfl, rfl⟩, rfl⟩, ?_⟩
  simp [t, Link.put, replaceCpu, row, a]; rfl

end Solver.Isa.Syscall
