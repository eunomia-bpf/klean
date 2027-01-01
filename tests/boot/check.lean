import Solver.EndToEnd.Boot

/-! A two-instruction entry loop in a real ELF64 byte string, run on a machine
which executes whatever memory holds. All composition premises are proved. -/
namespace BootCheck
open Solver.Core Solver.Machine.Image Solver.EndToEnd.Boot

def word (n v : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)

/-- One loadable segment at `0x1000`; `flags` are the program-header bits. -/
def elf (flags filesz : Nat) : ByteArray :=
  ⟨([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
    word 2 2 ++ word 2 0 ++ word 4 1 ++ word 8 0x1000 ++ word 8 64 ++ word 8 0 ++
    word 4 0 ++ word 2 64 ++ word 2 56 ++ word 2 1 ++ List.replicate 6 0 ++
    word 4 1 ++ word 4 flags ++ word 8 120 ++ word 8 0x1000 ++ word 8 0x1000 ++
    word 8 filesz ++ word 8 8 ++ word 8 1 ++
    [0x90, 0x75, 0x00] : List UInt8).toArray⟩

def platform : Platform :=
  ⟨.custom "test", .sequential, Nat, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

def pc (s : MachineState platform) : Nat := (s.cpus (0 : Nat)).arch

/-- `true` is a conditional branch to `0x1000`, `false` falls through. -/
def decode : List UInt8 → Option (Bool × Nat)
  | 0x90 :: _ => some (false, 1)
  | 0x75 :: _ => some (true, 2)
  | _ => none

def isa : Isa platform where
  Insn := Bool
  span := 1
  decode := decode
  pc := pc
  retire branch at_ len _ _ t := pc t = at_ + len ∨ (branch = true ∧ pc t = 0x1000)

def domain : Domain isa where
  A := Unit
  holds _ _ := True
  le _ _ := true
  le_sound _ _ _ _ _ := trivial
  next (branch : Bool) at_ len _ :=
    some ((at_ + len, ()) :: if branch then [(0x1000, ())] else [])
  next_sound := by
    intro branch at_ len _ out s _ t eq _ _ step
    cases eq
    rcases step with h | ⟨rfl, h⟩
    · exact ⟨_, List.mem_cons_self .., h, trivial⟩
    · exact ⟨(0x1000, ()), by simp, h, trivial⟩

def cert : Cert domain := ⟨[(0x1000, ()), (0x1001, ())], [(0x1003, ())]⟩

/-- The three instruction bytes must stay unchanged. -/
def code : Nat → Bool := fun a => decide (0x1000 ≤ a ∧ a < 0x1003)

def accepts (file : ByteArray) (keep : Nat → Bool) : Bool :=
  (parse file false).any fun img => check domain img keep () cert

/- Writable code is accepted; unstable code and a truncated file are not. -/
/-- info: (true, true, false, false) -/
#guard_msgs in
#eval (accepts (elf 5 3) code, accepts (elf 7 3) code,
  accepts (elf 5 3) (fun a => a != 0x1001 && code a), accepts (elf 5 4) code)

/-- The machine retires the instruction currently stored at the program counter. -/
def machine : MachineSemantics platform where
  step s l t := ∃ i len, decode (fetch s.memory (pc s) 1) = some (i, len) ∧
    isa.retire i (pc s) len s l t ∧ t.memory = s.memory

def Safe (s : MachineState platform) : Prop := 0x1000 ≤ pc s ∧ pc s ≤ 0x1003

theorem entry_safe {img : Image} {before : PhysicalMemory} {init : MachineState platform}
    (parsed : parse (elf 5 3) false = some img)
    (ok : check domain img code () cert = true)
    (entry : img.entry = 0x1000)
    (memory : init.memory = load img before) (start : pc init = 0x1000)
    (halted : ∀ s l t, pc s = 0x1003 → machine.step s l t → False) :
    ∀ s, Reachable machine init s → Safe s := by
  refine elf_boot_safety domain parsed ok memory ?_ ?_ (start.trans entry.symm)
    trivial ?_ ?_
  · rintro s l t _ ⟨_, _, _, _, same⟩ a b _
    rw [same]
  · rintro s l t _ _ ⟨i, len, dec, step, _⟩
    refine Or.inr fun j n found => ?_
    cases dec.symm.trans found
    exact step
  · rintro s ⟨n, mem, at_, _⟩
    change pc s = n.1 at at_
    simp only [cert, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> (unfold Safe; omega)
  · intro h _ exit s rest
    obtain ⟨_, n, mem, at_, _⟩ := exit
    change pc h = n.1 at at_
    simp only [cert, List.mem_singleton] at mem
    subst mem
    obtain ⟨tr, steps⟩ := rest
    cases steps with
    | refl => unfold Safe; omega
    | step first _ => exact (halted _ _ _ at_ first).elim

end BootCheck
