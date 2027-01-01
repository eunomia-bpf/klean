import Solver.Certificate.TestByte

namespace TestByteExample
open Solver.Core Solver.Machine.Arch.X86 Solver.Certificate.TestByte X86

-- Neither the base address nor the adjacent byte supplies the tested bit.
def input : Cpu :=
  let s : Cpu := { rip := 0x40 }
  ((s.setReg .q .r9 0xa0).writeMem .b 0x90 0x85).writeMem .b 0x91 0

def bytes : List UInt8 := [0x41, 0xf6, 0x41, 0xf0, 0x80]

example : Solver.Binary.decode bytes ≠ some (.user (instr .rcx (-16) 128 5)) := by decide +kernel
example : Solver.Binary.decode bytes ≠ some (.user (instr .r9 240 128 5)) := by decide +kernel
example : Solver.Binary.decode (bytes ++ [0x90]) = none := by decide +kernel
example : Solver.Binary.decode [0x41, 0xf6, 1] = none := by decide +kernel
example : Solver.Binary.decode [0xf0, 0xf6, 6, 1] ≠ some (.user (instr .rsi 0 1 4)) := by decide +kernel

example :
    let t := X86.step (instr .r9 (-16) 128 5) input
    output true t = true ∧ output false t = false ∧ t.rip = 0x45 ∧
    t.readMem .b 0x90 = 0x85 ∧ t.regs.get .r9 = 0xa0 ∧
    output true (X86.step (instr .r9 (-16) 2 5) input) = false ∧
    output false (X86.step (instr .r9 (-16) 0 5) input) = true := by decide +kernel

-- A selected transition can satisfy the dispatch premise and expose NZ.
open Solver.EndToEnd.Instruction
def p : Platform :=
  ⟨.x86_64, .sequential, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

def start : MachineState (platform p) :=
  let a : State := ⟨input, .user, fun _ => 0, fun _ => 0, 0, false, []⟩
  ⟨fun _ => ⟨a, (), fun _ => none, ()⟩, fun _ => 0, (), fun _ => (), (), (), ()⟩

def key : EnvSpec.Asm.Key :=
  ⟨"test.c", "f", "entry", 0, some "%r", false, [], "x86_64-linux-gnu", .unknown,
    "testb $2,$1", [], "={@ccnz},*m,i", [], "i8", ["ptr elementtype(i8) %p", "i32 128"]⟩

def M : MachineSemantics (platform p) where
  step s l t := Solver.Isa.x86Rule (p := p) key.site (X86.step (instr .r9 (-16) 128 5)) 0
    (s.cpus 0) l (t.cpus 0)

example : ∃ t, M.step start .tau t ∧ output true ((t.cpus 0).arch : State).isa = true := by
  let selectKey := fun _ : EnvSpec.Asm.Key => true
  let dispatch : Dispatch p := fun _ _ _ => some (0, key)
  have ok : Receipt bytes .r9 (-16) 128 true selectKey :=
    Solver.Certificate.TestByte.replay (by decide +kernel) _ _
  have binding : AllAssumptionsHold (residual M dispatch (occurrences selectKey (entry .r9 (-16) 128 5))) := by
    refine ⟨?_, trivial⟩
    intro s l t step i k e selected found
    simp [dispatch] at selected
    obtain ⟨rfl, rfl⟩ := selected
    simp [occurrences, selectKey] at found
    subst e
    exact step
  let a : State := (start.cpus 0).arch
  let t := replaceCpu start 0 { start.cpus 0 with arch := retire a (X86.step (instr .r9 (-16) 128 5) input) }
  have step : M.step start .tau t := ⟨rfl, rfl, rfl⟩
  exact ⟨t, step, (ok.2.2 M dispatch binding start .tau t step 0 key rfl rfl).trans rfl⟩

end TestByteExample
