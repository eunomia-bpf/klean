import Solver.EndToEnd.SyscallEntry

namespace SyscallEntryTest
open Solver.Core Solver.Binary Solver.Machine Solver.Machine.Privilege X86
open Solver.EndToEnd Solver.EndToEnd.SyscallEntry
open LinkedBlock (cpu code)
open TranslatedBlock (Maps tlb readText)

def base : Platform :=
  ⟨.x86_64, .sequential, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

def chunks : Chunks := [[0xb8, 1, 0, 0, 0], [0x0f, 5]]
def moves : List Stub.Move := [⟨.d, .rax, .imm 1, 5⟩]
def text : List UInt8 := chunks.flatten ++ [0xc3]

def word (n v : Nat) := (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)

-- Executable segment at VA 4096, PA 32. The continuation follows SYSCALL.
def elf : ByteArray :=
  ⟨([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
    word 2 2 ++ word 2 62 ++ word 4 1 ++ word 8 4096 ++ word 8 64 ++ word 8 0 ++
    word 4 0 ++ word 2 64 ++ word 2 56 ++ word 2 1 ++ List.replicate 6 0 ++
    word 4 1 ++ word 4 5 ++ word 8 120 ++ word 8 4096 ++ word 8 32 ++
    word 8 8 ++ word 8 8 ++ word 8 1 ++ text : List UInt8).toArray⟩

deriving instance DecidableEq for Image.Segment, Image.Image

def img : Image.Image := ⟨4096, [⟨32, ⟨text.toArray⟩, 8, false, true⟩]⟩

-- A relative jump at LSTAR reaches SYSRETQ.
def supervisor : PhysicalMemory := fun pa =>
  if pa < 64 then 0 else ([0xeb, 0, 0x48, 0x0f, 7] : List UInt8)[pa.toNat - 64]?.getD 0

def space : Privilege.Space where
  permitted v := decide (4096 ≤ v.addr ∧ v.addr < 4104)
  kernel v := if 4096 ≤ v.addr ∧ v.addr < 4104 then some (v.addr - 4064)
    else if 8192 ≤ v.addr ∧ v.addr < 8197 then some (v.addr - 8128) else none

def caller : Arch.X86.State where
  isa := { rip := 4096, regs := ((({} : Regs).set .rdi 3).set .rsi 128).set .rdx 12 }
  mode := .user
  cr := fun _ => 0
  msrFile := fun | .lstar => 8192 | .efer => 1 | .fmask => 512 | _ => 0
  systemFlags := 512
  shadow := false
  frames := []

def init : LinkedBlock.State base where
  cpus := fun _ => ⟨caller, [[0xeb, 0]], fun _ => none, ()⟩
  memory := Image.load img supervisor
  memorySys := ()
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

def trap := Stub.shuffle moves caller

example : args (Arch.X86.syscall trap) = (1, 3, 128, 12) ∧
    Arch.X86.irqEnabled (Arch.X86.syscall trap) = false := ⟨rfl, rfl⟩

def privatePA : Region := fun pa => decide (64 ≤ pa)

example (cfg : Arch.X86.Config) :
    ∃ t u v : LinkedBlock.State base,
      Steps (stubMachine base space (tlb init 0) (layout 4096 chunks)) init
        [.tau, .vis (.syscallEnter 0 1)] t ∧
      args (t.cpus 0).arch = (1, 3, 128, 12) ∧
      (TranslatedBlock.machine base space.kernel 0).step t .tau u ∧
      (returnMachine base space cfg 0).step u (.vis (.syscallReturn 0)) v ∧
      (v.cpus 0).arch.mode = .user ∧ (cpu v 0).rip = 4103 ∧ v.memory = init.memory := by
  have bound : BoundText space (tlb init 0) init.memory (layout 4096 chunks) := by
    apply linked (file := elf) (img := img) supervisor (by decide +kernel)
    intro x hx
    change x ∈ [⟨4096, [0xb8, 1, 0, 0, 0]⟩, ⟨4101, [0x0f, 5]⟩] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨32, ?_, rfl⟩
      intro j hj
      change j < 5 at hj
      have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine ⟨37, ?_, rfl⟩
      intro j hj
      change j < 2 at hj
      have h : j = 0 ∨ j = 1 := by omega
      rcases h with rfl | rfl <;> rfl
  have maps : Maps space.kernel (tlb init 0) 8192 64 2 := by
    intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  have stub : summarize 4096 chunks = some (.entry moves) := by
    have decoded : lift (layout 4096 chunks) = some (chain 4096 (Stub.entry moves)) := by
      decide +kernel
    rw [summarize, decoded]
    rfl
  obtain ⟨t, steps, _, arch, _, _, _, argsEq, _, _, ram, cache, control, _, _⟩ :=
    enter (s := init) (i := 0) (a := caller) (chunks := chunks) (ms := moves)
      rfl rfl rfl rfl stub bound rfl (by decide +kernel) maps rfl
  let b := Arch.X86.syscall trap
  let after := b.isa.setRip 8194
  let filled : Tlb := fun v =>
    if v = ⟨8193⟩ then some 65 else if v = ⟨8192⟩ then some 64 else none
  let u := TranslatedBlock.put t 0 after [] filled
  have jump : (TranslatedBlock.machine base space.kernel 0).step t .tau u := by
    simp only [TranslatedBlock.machine, control, cpu, arch, ram, cache]
    exact ⟨trivial, fun _ => rfl⟩
  have ua : (u.cpus 0).arch = Arch.X86.retire b after := by
    simp [u, TranslatedBlock.put, replaceCpu, arch]
    rfl
  have uc : tlb u 0 = filled := TranslatedBlock.tlb_put ..
  have ur : u.memory = init.memory := ram
  have saved : Saved trap (u.cpus 0).arch := by rw [ua]; intro r _; rfl
  have sep : Separate space (tlb u 0) privatePA := by
    rw [uc]
    intro v pa ok source
    simp [space] at ok
    have h : v ≠ ⟨8192⟩ ∧ v ≠ ⟨8193⟩ := by constructor <;> intro eq <;> subst v <;> contradiction
    simp [space, ok, filled, h] at source
    rw [← source]
    simp only [privatePA, decide_eq_false_iff_not]
    have lo : 4096 ≤ v.addr.toNat := ok.1
    have hi : v.addr.toNat < 4104 := ok.2
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le v.addr 4064 (by
      change 4064 ≤ v.addr.toNat
      omega)]
    change ¬64 ≤ v.addr.toNat - 4064
    omega
  obtain ⟨v, ret, _, mode, pc, _, _, mem, _⟩ := leave cfg (space := space) (pa := 66) (next := 39)
    saved (by unfold cpu; rw [ua]; exact rfl) (by rw [ua]; exact rfl) (by rw [ua]; dsimp only [after, b]; decide +kernel) rfl
    (by
      unfold cpu
      rw [ua, uc]
      dsimp only [after, b, filled]
      intro j hj
      change j < 3 at hj
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide +kernel)
    (by rw [ur]; rfl) (by
      rw [uc]
      intro j hj
      have : j = 0 := by omega
      subst j
      rfl) sep
  exact ⟨t, u, v, steps, argsEq, jump, ret, mode, pc, mem.trans ur⟩

-- The supervisor mapping is inaccessible even on a warm hit.
example : readText space.user init.memory (space.restrict (fun _ => some 64)) 8192 1 = none := rfl

-- A stale user alias to supervisor bytes must invalidate separation.
example : ¬ Separate space (fun _ => some 64) privatePA := by
  intro sep
  exact Bool.noConfusion (sep ⟨4096⟩ 64 rfl (.inr rfl))

-- Corrupting the trap byte invalidates the proposed instruction chain.
example : (summarize 4096 [[0xb8, 1, 0, 0, 0], [0x0f, 0xff]]).isSome = false := by
  decide +kernel

end SyscallEntryTest
