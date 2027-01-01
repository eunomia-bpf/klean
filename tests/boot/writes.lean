import Solver.EndToEnd.BootWrites

/-! A store in the entry code, checked against its own instruction bytes. Code
after the exit may rewrite those bytes, so protection over all executions is
false here while the checked entry composition still applies. -/
namespace BootWritesCheck
open Solver.Core Solver.Machine.Image Solver.EndToEnd.Boot

def word (n v : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)

/-- A writable, executable segment at `0x1000` holding one store instruction
    whose operand is the target offset. -/
def elf (offset : UInt8) : ByteArray :=
  ⟨([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
    word 2 2 ++ word 2 0 ++ word 4 1 ++ word 8 0x1000 ++ word 8 64 ++ word 8 0 ++
    word 4 0 ++ word 2 64 ++ word 2 56 ++ word 2 1 ++ List.replicate 6 0 ++
    word 4 1 ++ word 4 7 ++ word 8 120 ++ word 8 0x1000 ++ word 8 0x1000 ++
    word 8 2 ++ word 8 8 ++ word 8 1 ++ [0x88, offset] : List UInt8).toArray⟩

def platform : Platform :=
  ⟨.custom "test", .sequential, Nat, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

def pc (s : MachineState platform) : Nat := (s.cpus (0 : Nat)).arch

def decode : List UInt8 → Option (Nat × Nat)
  | [0x88, offset] => some (0x1000 + offset.toNat, 2)
  | _ => none

def isa : Isa platform where
  Insn := Nat
  span := 2
  decode := decode
  pc := pc
  retire target at_ len s _ t := pc t = at_ + len ∧
    ∀ p : UInt64, p ≠ UInt64.ofNat target → t.memory p = s.memory p

def domain : Domain isa where
  A := Unit
  holds _ _ := True
  le _ _ := true
  le_sound _ _ _ _ _ := trivial
  next _ at_ len _ := some [(at_ + len, ())]
  next_sound := by
    intro _ at_ len _ out s _ t eq _ _ step
    cases eq
    exact ⟨_, List.mem_cons_self .., step.1, trivial⟩

/-- The target is a fixed offset from `0x1000`, so it never wraps. -/
def footprint : Footprint domain where
  writes (target : Nat) _ _ _ := if target < 2 ^ 64 then some [(target, 1)] else none
  sound := by
    intro (target : Nat) at_ len _ ws s _ t reported _ _ step p changed
    split at reported
    case isFalse => cases reported
    rename_i small
    cases reported
    have hit : p = UInt64.ofNat target :=
      Classical.byContradiction fun other => changed (step.2 p other)
    subst hit
    refine ⟨_, List.mem_cons_self .., ?_⟩
    simp [Nat.mod_eq_of_lt small]

def cert : Cert domain := ⟨[(0x1000, ())], [(0x1002, ())]⟩

def code : Nat → Bool := fun a => decide (0x1000 ≤ a ∧ a < 0x1002)

def accepts (offset : UInt8) : Bool :=
  (parse (elf offset) false).any fun img =>
    checkProtected domain footprint img code () cert

/- A store past the code is accepted; either code byte as target is rejected,
   although the control-flow check alone accepts it. -/
/-- info: (true, false, false, true) -/
#guard_msgs in
#eval (accepts 5, accepts 0, accepts 1,
  (parse (elf 0) false).any fun img => check domain img code () cert)

/-- Entry code retires what memory holds; after the exit anything may be written. -/
def machine : MachineSemantics platform where
  step s l t := pc s = 0x1002 ∨
    ∃ target len, decode (fetch s.memory (pc s) 2) = some (target, len) ∧
      isa.retire target (pc s) len s l t

def Safe (s : MachineState platform) : Prop := 0x1000 ≤ pc s

theorem entry_safe {img : Image} {before : PhysicalMemory} {init : MachineState platform}
    (parsed : parse (elf 5) false = some img)
    (ok : checkProtected domain footprint img code () cert = true)
    (entry : img.entry = 0x1000)
    (memory : init.memory = load img before) (start : pc init = 0x1000)
    (later : ∀ h, pc h = 0x1002 → ∀ s, Reachable machine h s → Safe s) :
    ∀ s, Reachable machine init s → Safe s := by
  refine elf_protected_safety domain parsed ok memory ?_ (start.trans entry.symm)
    trivial ?_ ?_
  · rintro s l t _ ⟨n, mem, at_, _⟩ step
    change pc s = n.1 at at_
    simp only [cert, List.mem_singleton] at mem
    subst mem
    rcases step with done | ⟨target, len, dec, step⟩
    · rw [at_] at done
      exact absurd done (by decide)
    refine Or.inr fun j n found => ?_
    cases dec.symm.trans found
    exact step
  · rintro s ⟨n, mem, at_, _⟩
    change pc s = n.1 at at_
    simp only [cert, List.mem_singleton] at mem
    subst mem
    unfold Safe; omega
  · intro h _ exit s rest
    obtain ⟨_, n, mem, at_, _⟩ := exit
    change pc h = n.1 at at_
    simp only [cert, List.mem_singleton] at mem
    subst mem
    exact later h at_ s rest

end BootWritesCheck
