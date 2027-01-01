import Solver.Core.Cpu
import Solver.Machine.Interrupt
import Solver.Isa.X86

/-! Successful long-mode transitions. The ISA byte store is a local virtual
memory view. Linking it to physical memory, validating descriptors, access
rights, stack faults, MSR availability and translating instruction bytes are
separate obligations. Trap frames abstract the descriptor and stack layout. -/
namespace Solver.Machine.Arch.X86
open Solver.Core _root_.X86

inductive Mode where
  | kernel | user
  deriving DecidableEq

inductive CR where
  | cr0 | cr2 | cr3 | cr4
  deriving DecidableEq

/-- Named registers have one storage location, including the ISA segment bases.
The platform decodes numeric indices before invoking these rules. -/
inductive MSR where
  | efer | gsBase | kernelGsBase | fsBase | lstar | fmask | other (index : UInt32)
  deriving DecidableEq

structure Frame where
  mode : Mode
  rip : Val
  rsp : Val
  flags : Val
  vector : Nat
  error : Option Val

structure State where
  isa : Cpu
  mode : Mode
  cr : CR → Val
  msrFile : MSR → Val
  systemFlags : Val
  shadow : Bool
  frames : List Frame

def State.read (a : State) : MSR → Val
  | .gsBase => a.isa.gsBase
  | .fsBase => a.isa.fsBase
  | r => a.msrFile r

def State.write (a : State) (r : MSR) (v : Val) : State :=
  match r with
  | .gsBase => { a with isa := { a.isa with gsBase := v } }
  | .fsBase => { a with isa := { a.isa with fsBase := v } }
  | _ => { a with msrFile := fun k => if k = r then v else a.msrFile k }

def swapgs (a : State) : State :=
  (a.write .gsBase (a.read .kernelGsBase)).write .kernelGsBase (a.read .gsBase)

theorem swapgs_bases (a : State) :
    (swapgs a).read .gsBase = a.read .kernelGsBase ∧
    (swapgs a).read .kernelGsBase = a.read .gsBase := ⟨rfl, rfl⟩

private def bit (b : Bool) (n : Nat) : Val := if b then 1 <<< n else 0

/-- The arithmetic flags and DF always come from the last ISA step. -/
def flags (a : State) : Val :=
  let f := a.isa.flags
  (a.systemFlags &&& 0x3F7300) ||| 2 ||| bit f.cf 0 ||| bit f.pf 2 |||
    bit f.af 4 ||| bit f.zf 6 ||| bit f.sf 7 ||| bit f.df 10 ||| bit f.of 11

def restore (a : State) (v : Val) : State :=
  let f : Flags := ⟨v[0], v[2], v[4], v[6], v[7], v[11], v[10]⟩
  { a with systemFlags := v, isa := a.isa.setFlags f, shadow := false }

def irqEnabled (a : State) : Bool := a.systemFlags[9]

theorem flags_if (a : State) : (flags a)[9] = irqEnabled a := by
  simp [flags, irqEnabled, bit, apply_ite (fun x : Val => x[9])]

def deliverable (a : State) : Bool := irqEnabled a && !a.shadow

def cli (a : State) : State :=
  { a with systemFlags := a.systemFlags &&& ~~~(512 : Val), shadow := false }

def sti (a : State) : State :=
  { a with systemFlags := a.systemFlags ||| 512, shadow := !irqEnabled a }

/-- Only retirement consumes the shadow. A compiler fence or an interrupt
request does not retire an instruction. -/
def retire (a : State) (cpu : Cpu) : State := { a with isa := cpu, shadow := false }

theorem sti_shadow (a : State) (h : irqEnabled a = false) (cpu : Cpu) :
    irqEnabled (sti a) = true ∧ deliverable (sti a) = false ∧
    deliverable (retire (sti a) cpu) = true ∧ deliverable (sti (sti a)) = true := by
  simp [deliverable, retire, sti, irqEnabled] at h ⊢
  exact h

/-- STAC and CLAC change AC independently of IF. Permission checks on
subsequent accesses also depend on CR4, page rights and the access kind. -/
def setAC (a : State) (value : Bool) : State :=
  { retire a (a.isa.advance 3) with systemFlags :=
      if value then a.systemFlags ||| 0x40000 else a.systemFlags &&& ~~~(0x40000 : Val) }

theorem setAC_flags (a : State) (value : Bool) :
    (flags (setAC a value))[18] = value ∧ irqEnabled (setAC a value) = irqEnabled a ∧
    ∀ j (h : j < 64), j ≠ 18 → (flags (setAC a value))[j] = (flags a)[j] := by
  refine ⟨?_, ?_, ?_⟩
  · cases value <;> simp [setAC, retire, flags, Cpu.advance, bit, apply_ite (fun x : Val => x[18])]
  · cases value <;> simp [setAC, irqEnabled]
  · intro j hj ne
    have z : (0x40000 : Val)[j] = false := by
      change (1#64 <<< 18)[j] = false
      rw [BitVec.getElem_shiftLeft, BitVec.getElem_one]
      simp
      omega
    cases value <;> simp only [flags, setAC, retire, Cpu.advance, Bool.false_eq_true, ite_false,
      ite_true, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, z] <;> simp

def savedFlags (a : State) : Val := flags a &&& ~~~(0x30000 : Val)

def pushfq (a : State) : State :=
  retire a ((a.isa.push .q (savedFlags a)).advance 1)

def popfq (a : State) : State :=
  let (v, cpu) := a.isa.popValue .q
  restore (retire a (cpu.advance 1)) ((v &&& 0x247FD5) ||| (a.systemFlags &&& 0x180000))

theorem readBack (m : Mem) (a v : Val) :
    (m.writeSize .q a v).readSize .q a = v := by
  simp [Mem.writeSize, Mem.readSize, Size.bytes, Mem.writeN, Mem.readN, BitVec.add_assoc,
    Mem.read_write_ne]
  ext i hi
  simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  rw [← BitVec.getLsbD_eq_getElem]
  grind

theorem pushfq_popfq_if (a : State) : irqEnabled (popfq (pushfq a)) = irqEnabled a := by
  simp [popfq, pushfq, Cpu.popValue, Cpu.push, Cpu.advance, Cpu.setReg,
    Cpu.writeMem, Cpu.readMem, Value.writeView, retire, restore, irqEnabled, readBack,
    savedFlags, flags, bit]
  simp [apply_ite (fun x : Val => x[9])]

/-- PUSHFQ followed by the upstream register POP. The stack write persists. -/
theorem saveFlags (a : State) (dst : GPR) (len : Nat)
    (live : a.isa.stopped = false) (ne : dst ≠ .rsp) :
    let t := _root_.X86.step ⟨.pop .q (.reg dst), len⟩ (pushfq a).isa
    t.regs.get dst = savedFlags a ∧ t.regs.get .rsp = a.isa.regs.get .rsp ∧
    t.mem = (pushfq a).isa.mem ∧ t.stopped = false := by
  have hp : (pushfq a).isa.stopped = false := live
  simp [step, hp, Cpu.popValue, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
    Value.writeView, Regs.get_set_ne _ _ _ _ ne]
  simp [pushfq, retire, Cpu.advance, Cpu.push, Cpu.setReg, Cpu.readMem, Cpu.writeMem,
    Value.writeView, readBack, Size.bytes, Cpu.stopped] at live ⊢
  exact ⟨by grind, live⟩

/-- A fault or interrupt gate saves the interrupted context. The supplied
entry stack is the post-frame stack pointer, with an error word for #PF. -/
structure Gate where
  target : Val
  stack : Val
  mask : Bool

def enter (a : State) (g : Gate) (vector : Nat) (error : Option Val) : State :=
  let frame := Frame.mk a.mode a.isa.rip (a.isa.regs.get .rsp) (flags a) vector error
  let cpu := (a.isa.setReg .q .rsp g.stack).setRip g.target
  let b := { a with isa := cpu, mode := .kernel, shadow := false, frames := frame :: a.frames,
                    systemFlags := a.systemFlags &&& ~~~(0x14100 : Val) }
  if g.mask then cli b else b

def pageFault (a : State) (g : Gate) (va : VirtAddr) (code : Val) : State :=
  enter { a with cr := fun r => if r = .cr2 then va.toBitVec else a.cr r } g 14 (some code)

/-- The handler has removed any error word and validated the return frame. -/
def iretq (a : State) (f : Frame) (rest : List Frame) : State :=
  restore { a with mode := f.mode, frames := rest, isa := (a.isa.setReg .q .rsp f.rsp).setRip f.rip } f.flags

/-- With the saved frame intact, even the incoming arithmetic flags and
stack register survive gate entry and immediate return. This concerns the
abstract frame. Actual handler instructions need their own frame proof. -/
theorem iretq_gate_isa (a : State) (g : Gate) (v : Nat) (error : Option Val) :
    let f := Frame.mk a.mode a.isa.rip (a.isa.regs.get .rsp) (flags a) v error
    (iretq (enter a g v error) f a.frames).isa = a.isa := by
  have hr (r : Regs) : r.set .rsp (r.get .rsp) = r := rfl
  cases h : g.mask <;>
    simp [enter, h, iretq, cli, restore, Cpu.setFlags, Cpu.setRip, Cpu.setReg,
      Value.writeView, hr, flags, bit, apply_ite (fun x : Val => x[0]),
      apply_ite (fun x : Val => x[2]), apply_ite (fun x : Val => x[4]),
      apply_ite (fun x : Val => x[6]), apply_ite (fun x : Val => x[7]),
      apply_ite (fun x : Val => x[10]), apply_ite (fun x : Val => x[11])]

theorem iretq_enter_isa (a : State) (g : Gate) (v : Nat) :
    let f := Frame.mk a.mode a.isa.rip (a.isa.regs.get .rsp) (flags a) v none
    (iretq (enter a g v none) f a.frames).isa = a.isa :=
  iretq_gate_isa a g v none

theorem fault_frame (a : State) (g : Gate) (va : VirtAddr) (code : Val) :
    let b := pageFault a g va code
    b.cr .cr2 = va.toBitVec ∧ b.mode = .kernel ∧ b.isa.rip = g.target ∧
    b.frames.head? = some ⟨a.mode, a.isa.rip, a.isa.regs.get .rsp, flags a, 14, some code⟩ := by
  unfold pageFault enter
  cases g.mask <;> exact ⟨rfl, rfl, rfl, rfl⟩

def syscall (a : State) : State :=
  let saved := flags a &&& ~~~(0x10000 : Val)
  let cpu := ((a.isa.setReg .q .rcx (a.isa.rip + 2)).setReg .q .r11 saved).setRip (a.read .lstar)
  restore { a with isa := cpu, mode := .kernel } (saved &&& ~~~(a.read .fmask))

def sysret (a : State) : State :=
  restore { a with isa := a.isa.setRip (a.isa.regs.get .rcx), mode := .user }
    (a.isa.regs.get .r11 &&& 0x3C7FD7)

theorem syscall_return (a : State) :
    (syscall a).isa.rip = a.read .lstar ∧ (syscall a).mode = .kernel ∧
    (sysret (syscall a)).isa.rip = a.isa.rip + 2 ∧ (sysret (syscall a)).mode = .user ∧
    irqEnabled (sysret (syscall a)) = irqEnabled a := by
  simp [syscall, sysret, restore, Cpu.setFlags, Cpu.setRip, Cpu.setReg,
    Value.writeView, irqEnabled, flags, bit, apply_ite (fun x : Val => x[9])]

abbrev Tlb := VirtAddr → Option PhysAddr

def platform (p : Platform) : Platform :=
  { p with archId := .x86_64, ArchState := State, TlbState := Tlb }

structure Config where
  pageKey : VirtAddr → VirtAddr
  crTag : CR → Nat
  msrTag : MSR → Nat
  afterCR : CR → Val → Tlb → Tlb

def invlpg (cfg : Config) (va : VirtAddr) (cache : Tlb) : Tlb :=
  fun x => if cfg.pageKey va = cfg.pageKey x then none else cache x

theorem invlpg_page (cfg : Config) (va x : VirtAddr) (cache : Tlb)
    (h : cfg.pageKey va = cfg.pageKey x) : invlpg cfg va cache x = none := by
  simp [invlpg, h]

/-- A decoded operation. Lengths and resolved operands are supplied by the
decoder. CR and MSR moves have explicit destinations or sources. -/
inductive Op where
  | cli | sti | swapgs | pushfq | popfq | syscall | sysret | iretq
  | setAC (value : Bool) (smapSupported : Bool)
  | readCR (r : CR) (dst : GPR) (len : Nat)
  | writeCR (r : CR) (src : GPR) (len : Nat)
  | rdmsr (r : MSR)
  | wrmsr (r : MSR)
  | invlpg (va : VirtAddr) (len : Nat)
  | fault (g : Gate) (va : VirtAddr) (code : Val)
  | irq (g : Gate) (vector : Nat)

def enabled (cfg : Config) (a : State) : Op → Prop
  | .setAC _ supported => a.mode = .kernel ∧ supported = true
  | .irq .. => deliverable a = true
  | .fault .. | .pushfq => True
  | .rdmsr r | .wrmsr r => a.mode = .kernel ∧ (a.isa.getReg .d .rcx).toNat = cfg.msrTag r
  | .syscall => (a.read .efer)[0] = true
  | .sysret => a.mode = .kernel ∧ (a.read .efer)[0] = true ∧ canonical (a.isa.regs.get .rcx) = true
  | .iretq => a.mode = .kernel ∧ a.frames ≠ []
  | _ => a.mode = .kernel

variable {p : Platform}

def execute (cfg : Config) (i : CpuId) (c : CpuState (platform p)) (op : Op) :
    Label × CpuState (platform p) :=
  let a : State := c.arch
  let cpu := a.isa
  let done := fun (b : State) (l : Label) => (l, { c with arch := b })
  let advance := fun (b : State) (n : Nat) => { b with isa := b.isa.advance n }
  match op with
  | .cli => done (advance (cli a) 1) .tau
  | .sti => done (advance (sti a) 1) .tau
  | .setAC value _ => done (setAC a value) .tau
  | .swapgs => done (retire (swapgs a) ((swapgs a).isa.advance 3)) .tau
  | .pushfq => done (pushfq a) .tau
  | .popfq => done (popfq a) .tau
  | .syscall => done (syscall a) (.vis (.syscallEnter i (cpu.regs.get .rax).toNat))
  | .sysret => done (sysret a) (.vis (.syscallReturn i))
  | .iretq =>
    match a.frames with
    | [] => (.vis (.fault i "empty frame"), c)
    | f :: rest => done (iretq a f rest) (.vis (if f.error.isSome then .exceptionReturn i
                                                else .irqReturn i f.vector))
  | .readCR r dst n =>
    done (retire a ((cpu.setReg .q dst (a.cr r)).advance n))
      (.vis (.readSysReg i (cfg.crTag r) (a.cr r).toNat.toUInt64))
  | .writeCR r src n =>
    let v := cpu.regs.get src
    let b := { retire a (cpu.advance n) with cr := fun k => if k = r then v else a.cr k }
    (.vis (.writeSysReg i (cfg.crTag r) v.toNat.toUInt64),
      { c with arch := b, tlb := cfg.afterCR r v c.tlb })
  | .rdmsr r =>
    let v := a.read r
    let t := (cpu.setReg .d .rax v).setReg .d .rdx (v >>> 32)
    done (retire a (t.advance 2)) (.vis (.readSysReg i (cfg.msrTag r) v.toNat.toUInt64))
  | .wrmsr r =>
    let v := (cpu.getReg .d .rdx <<< 32) ||| cpu.getReg .d .rax
    done ((retire a (cpu.advance 2)).write r v) (.vis (.writeSysReg i (cfg.msrTag r) v.toNat.toUInt64))
  | .invlpg va n =>
    (.vis (.tlbInvalidate i (some va)),
      { c with arch := retire a (cpu.advance n), tlb := invlpg cfg va c.tlb })
  | .fault g va code => done (pageFault a g va code) (.vis (.exceptionEnter i 14 code.toNat.toUInt64))
  | .irq g v => done (enter a g v none) (.vis (.irqDeliver i v))

/-- The enclosing controller must authorize delivery. The decoder and
platform supply the set of valid successful operations at each CPU. -/
def rule (cfg : Config) (valid : CpuId → CpuState (platform p) → Op → Prop) :
    CpuRule (platform p) :=
  fun i c l d => ∃ op, valid i c op ∧ enabled cfg c.arch op ∧ execute cfg i c op = (l, d)

/-- Immediate retry with an intact abstract frame and register file.
A handler must separately justify this return state and any TLB changes.
CR2 retains the fault address and IRETQ does not recreate an STI shadow. -/
theorem pageFault_retry (cfg : Config) (a : State) (g : Gate) (va : VirtAddr) (code : Val)
    (i : CpuId) (c : CpuState (platform p)) (atGate : c.arch = pageFault a g va code) :
    ∃ d, rule cfg (fun j _ op => j = i ∧ op = .iretq) i c (.vis (.exceptionReturn i)) d ∧
      let b : State := d.arch
      b.isa = a.isa ∧ b.mode = a.mode ∧ b.frames = a.frames ∧ b.cr .cr2 = va.toBitVec ∧
      irqEnabled b = irqEnabled a ∧ b.shadow = false ∧ d.control = c.control ∧ d.tlb = c.tlb := by
  let f : Frame := ⟨a.mode, a.isa.rip, a.isa.regs.get .rsp, flags a, 14, some code⟩
  let b := iretq (pageFault a g va code) f a.frames
  have frames : (c.arch : State).frames = f :: a.frames := by
    rw [atGate]
    unfold pageFault enter
    cases g.mask <;> rfl
  refine ⟨{ c with arch := b }, ⟨.iretq, ⟨rfl, rfl⟩, ⟨?_, ?_⟩, ?_⟩,
    ?_, rfl, rfl, (fault_frame a g va code).1, flags_if a, rfl, rfl, rfl⟩
  · rw [atGate]
    exact (fault_frame a g va code).2.1
  · rw [frames]
    simp
  · simp only [execute, atGate, b, f]
    unfold pageFault enter
    cases g.mask <;> rfl
  · exact iretq_gate_isa { a with cr := fun r => if r = .cr2 then va.toBitVec else a.cr r }
      g 14 (some code)

theorem delivery_requires_if (cfg : Config)
    (valid : CpuId → CpuState (platform p) → Op → Prop)
    (i : CpuId) (c d : CpuState (platform p)) (v : Nat)
    (step : rule cfg valid i c (.vis (.irqDeliver i v)) d) :
    irqEnabled c.arch = true ∧ (c.arch : State).shadow = false := by
  obtain ⟨op, _, h, he⟩ := step
  cases op <;> simp [execute] at he
  · split at he <;> simp_all <;> split at he <;> simp_all
  · simpa [enabled, deliverable] using h

/-- For every enabled privileged operation only an IF transition by STI
can leave the next instruction boundary in shadow. -/
theorem shadow_origin (cfg : Config) (i : CpuId) (c : CpuState (platform p)) (op : Op)
    (ok : enabled cfg c.arch op)
    (on : ((execute cfg i c op).2.arch : State).shadow = true) :
    op = .sti ∧ irqEnabled c.arch = false ∧ irqEnabled (execute cfg i c op).2.arch = true := by
  cases op <;> simp [execute, cli, sti, retire, setAC, pushfq, popfq, restore, syscall, sysret,
    enabled] at ok on ⊢
  · simp [irqEnabled] at on ⊢
    exact on
  · split at on
    · exact ok.2 (by assumption)
    · simp [iretq, restore] at on
  · unfold State.write at on
    split at on <;> contradiction
  · unfold pageFault enter at on
    split at on <;> contradiction
  · unfold enter at on
    split at on <;> contradiction

/-- A local invariant for arbitrary mixes of privileged instructions,
faults and interrupts. Software control is independent of IF. -/
theorem shadow_safe (cfg : Config) (valid : CpuId → CpuState (platform p) → Op → Prop)
    (i : CpuId) (init : MachineState (platform p))
    (start : ((init.cpus i).arch : State).shadow = true → irqEnabled (init.cpus i).arch = true) :
    ∀ s, Reachable (CpuRule.machine (rule cfg valid)) init s →
      ((s.cpus i).arch : State).shadow = true → irqEnabled (s.cpus i).arch = true := by
  let R := rule cfg valid
  let inv := fun c : CpuState (platform p) => (c.arch : State).shadow = true → irqEnabled c.arch = true
  refine (CpuRule.view R i).sound_reachable (Inv := inv) (a₀ := init.cpus i) rfl start ?_ ?_
  · rintro c l d ih (rfl | ⟨op, _, ok, eq⟩)
    · exact ih
    have hd : (execute cfg i c op).2 = d := congrArg Prod.snd eq
    subst d
    exact fun on => (shadow_origin cfg i c op ok on).2.2
  · intro c s ih h
    change s.cpus i = c at h
    exact h.symm ▸ ih

theorem control_preserved (cfg : Config) (i : CpuId) (c : CpuState (platform p)) (op : Op) :
    (execute cfg i c op).2.control = c.control := by
  cases op <;> try rfl
  simp only [execute]
  split <;> rfl


/-- Bind the controller to the architectural IF, shadow and gate transitions.
A controller return without a matching IRQ frame needs an explicit platform
response (for example, fault entry). It cannot restore an exception frame. -/
def irqPorts (count : Nat) (gate : Nat → State → Gate) (badReturn : Nat → State → State) :
    Interrupt.Ports (platform p) where
  cpuCount := count
  enabled c := irqEnabled c.arch
  shadow c := (c.arch : State).shadow
  enter v c := { c with arch := enter c.arch (gate v c.arch) v none }
  resume v c :=
    let a : State := c.arch
    let b := match a.frames with
      | f :: rest => if f.vector = v ∧ f.error = none then iretq a f rest else badReturn v a
      | [] => badReturn v a
    { c with arch := b }

/-- A pending request is retained across a blocked delivery immediately
after STI. Raising the request is not the retirement of the next instruction. -/
theorem sti_pending (count : Nat) (gate : Nat → State → Gate) (badReturn : Nat → State → State)
    (s : MachineState (Interrupt.platform (platform p))) (i : CpuId) (dev : DeviceId) (v : Nat)
    (a : State) (off : irqEnabled a = false)
    (after : (s.cpus i).arch = { sti a with isa := a.isa.advance 1 }) :
    let M := Interrupt.semantics (irqPorts (p := p) count gate badReturn)
    ∃ t, M.step s (.vis (.irqRaise dev v)) t ∧ t.irq.pending dev v = true ∧
      ∀ u, ¬ M.step t (.vis (.irqDeliver i v)) u := by
  apply Interrupt.blocked_raise
  right
  right
  change ((s.cpus i).arch : State).shadow = true
  rw [after]
  simp [sti, off]

theorem irq_roundtrip (count : Nat) (gate : Nat → State → Gate) (badReturn : Nat → State → State)
    (c : CpuState (Interrupt.platform (platform p))) (v : Nat) :
    let ports := irqPorts (p := p) count gate badReturn
    let t : State := (ports.resume v (ports.enter v c)).arch
    let a : State := c.arch
    t.isa.rip = a.isa.rip ∧ t.mode = a.mode ∧ t.frames = a.frames ∧
      irqEnabled t = irqEnabled a := by
  cases h : (gate v c.arch).mask <;>
    simp [irqPorts, enter, h, cli, iretq, restore, Cpu.setFlags, Cpu.setRip,
      irqEnabled, flags, bit, apply_ite (fun x : Val => x[9])]

end Solver.Machine.Arch.X86
