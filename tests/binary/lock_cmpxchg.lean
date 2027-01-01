import Solver.Certificate.LockCmpxchg

namespace LockCmpxchgExample
open Solver.Core Solver.Machine.Arch.X86 Solver.Certificate.LockCmpxchg X86
open Solver.EndToEnd.Instruction

def input (acc : Val) (zf : Bool) : Cpu :=
  let s : Cpu := { rip := 0x40 }
  let s := (s.setFlags { s.flags with zf := zf }).setReg .q .rax acc
  let s := (s.setReg .q .rsi 0x100).setReg .q .rdi 0xccccccccdeadbeef
  s.writeMem .q 0x100 0x1122334480000007

def p : Platform :=
  ⟨.x86_64, .sequential, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

def start (acc : Val) (zf : Bool) : MachineState (platform p) :=
  let a : State := ⟨input acc zf, .user, fun _ => 0, fun _ => 0, 0, false, []⟩
  ⟨fun _ => ⟨a, (), fun _ => none, ()⟩, fun _ => 0, (), fun _ => (), (), (), ()⟩

def key : EnvSpec.Asm.Key :=
  ⟨"test.c", "f", "entry", 0, some "%r", false, [], "x86_64-linux-gnu", .x86LockCmpxchg,
    "lock ; cmpxchg $3, $1", ["sideeffect"], "={ax},=*m,{ax},r,~{memory},~{flags}",
    ["memory", "flags"], "i32", ["ptr elementtype(i32) %p", "i32 %old", "i32 %new"]⟩

def M : MachineSemantics (platform p) where
  step s l t := Solver.Isa.x86Rule (p := p) key.site (X86.step (instr .d .rsi .rdi 4)) 0
    (s.cpus 0) l (t.cpus 0)

def Observed (acc : Val) (zf : Bool) (post : Cpu → Prop) : Prop :=
  ∃ t, M.step (start acc zf) (Solver.Isa.marker key.site 0) t ∧ post ((t.cpus 0).arch : State).isa

theorem selected {acc : Val} {zf : Bool} {post : Cpu → Prop}
    (h : post (effect .d .rsi .rdi 4 (input acc zf))) : Observed acc zf post := by
  let selectKey := fun _ : EnvSpec.Asm.Key => true
  let dispatch : Dispatch p := fun _ _ _ => some (0, key)
  have ok := Solver.Certificate.LockCmpxchg.replay .d .rsi .rdi 4 selectKey
  have binding : AllAssumptionsHold (residual M dispatch (occurrences selectKey (entry .d .rsi .rdi 4))) := by
    refine ⟨?_, trivial⟩
    intro s l t step i k e selected found
    simp [dispatch] at selected
    obtain ⟨rfl, rfl⟩ := selected
    simp [occurrences, selectKey] at found
    subst e
    exact step
  let s := start acc zf
  let a : State := (s.cpus 0).arch
  let t := replaceCpu s 0 { s.cpus 0 with arch := retire a (X86.step (instr .d .rsi .rdi 4) a.isa) }
  have step : M.step s (Solver.Isa.marker key.site 0) t := ⟨rfl, rfl, rfl⟩
  refine ⟨t, step, ?_⟩
  rw [(ok.2 M dispatch binding s _ t step 0 key rfl rfl).1]
  exact h

-- Equal low words preserve all of RAX and the adjacent four bytes.
example : Observed 0xaaaaaaaa80000007 false fun t =>
    t.flags.zf = true ∧ t.regs.get .rax = 0xaaaaaaaa80000007 ∧
    t.readMem .q 0x100 = 0x11223344deadbeef ∧ t.rip = 0x44 := by
  apply selected
  decide +kernel

-- A failed comparison writes EAX, zero-extending the old word even with bit 31 set.
example : Observed 0xaaaaaaaa80000008 true fun t =>
    t.flags.zf = false ∧ t.regs.get .rax = 0x80000007 ∧
    t.mem = (input 0xaaaaaaaa80000008 true).mem := by
  apply selected
  exact ⟨by decide +kernel, by decide +kernel, rfl⟩

end LockCmpxchgExample
