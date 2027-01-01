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

/-- A template shared by sites with the same output constraint and ordered
input constraints and types. Operand values vary between occurrences. -/
structure Layout where
  output : String
  inputs : List (String × String)

private def inputReg : String → Option GPR
  | "0" | "{ax}" | "{rax}" => some .rax
  | "{bx}" | "{rbx}" => some .rbx
  | "{dx}" | "{rdx}" => some .rdx
  | "{si}" | "{rsi}" => some .rsi
  | "{di}" | "{rdi}" => some .rdi
  | "{bp}" | "{rbp}" => some .rbp
  | "{r8}" => some .r8
  | "{r9}" => some .r9
  | "{r10}" => some .r10
  | "{r12}" => some .r12
  | "{r13}" => some .r13
  | "{r14}" => some .r14
  | "{r15}" => some .r15
  | _ => none

private def Layout.slots (l : Layout) := l.inputs.map fun (c, ty) => (inputReg c, ty)

/-- The only output is RAX, so tying an input to output zero selects
the same register as a fixed accumulator constraint. Reject aliases. -/
def Layout.check (l : Layout) (n : Nat) : Bool :=
  let regs := l.slots.map Prod.fst
  (l.output == "={ax}" || l.output == "={rax}") &&
    regs.all (fun r => r.isSome && regs.count r == 1) &&
    decide (l.slots[n]? = some (some .rax, "i64"))

/-- External register allocation for all inputs. Values are the full
register words at entry, including the high bits of narrow arguments. -/
def Layout.Bound (l : Layout) (a : State) (values : Nat → Val) : Prop :=
  ∀ j r ty, l.slots[j]? = some (some r, ty) → a.isa.regs.get r = values j

/-- A successful entry carries the selected input as its observable number.
The handler and the return to the calling instruction stream are separate. -/
def Numbered (l : Layout) (n : Nat) (bs : X64.Bytes) : Prop :=
  Direction.enter.bytes = bs ∧ l.check n = true ∧
  ∀ {P : Platform} (cfg : Config) (i : CpuId) (s : MachineState (platform P)) (values : Nat → Val),
    let a : State := (s.cpus i).arch
    l.Bound a values → a.isa.stopped = false → X64.fetch a bs → enabled cfg a .syscall →
    let t := Link.put (row P cfg .enter) i s
    (CpuRule.machine (rule cfg (fun _ _ op => op = .syscall))).step s
      (.vis (.syscallEnter i (values n).toNat)) t ∧
    (t.cpus i).arch.isa.regs.get .rax = values n ∧
    (t.cpus i).arch.isa.regs.get .rcx = a.isa.rip + 2

theorem numbered {l : Layout} {n : Nat} {bs : X64.Bytes}
    (bytes : Effect .enter bs) (checked : l.check n = true) : Numbered l n bs := by
  refine ⟨bytes.1, checked, ?_⟩
  intro P cfg i s values a bound live fetch ok t
  have slot : l.slots[n]? = some (some .rax, "i64") :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
  have number := bound n .rax "i64" slot
  obtain ⟨step, arch, _⟩ := bytes.2 cfg i s live fetch ok
  have label : Direction.enter.label i a = .vis (.syscallEnter i (values n).toNat) := by
    simp only [Direction.label, number]
  refine ⟨label ▸ step, ?_⟩
  obtain ⟨_, _, _, _, saved, _, _, _, _, _, frame⟩ := entry_frame a
  rw [show (t.cpus i).arch = syscall a from arch]
  exact ⟨(frame .rax (by decide) (by decide)).trans number, saved⟩

end Solver.Isa.Syscall
