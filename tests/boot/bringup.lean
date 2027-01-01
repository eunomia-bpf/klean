import Solver.EndToEnd.Bringup

/-! Two processors started from one ELF64 byte string. The first releases the
second by writing its program counter. The machine also has an instruction which
erases memory, so write protection is false in arbitrary states and holds only
because both processors stay inside their certificates. -/
namespace BringupCheck
open Solver.Core Solver.Machine.Image Solver.EndToEnd.Boot Solver.EndToEnd.Bringup

def word (n v : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)

/-- `release; spin` for the first processor, then `spin` for the second. -/
def elf : ByteArray :=
  ⟨([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
    word 2 2 ++ word 2 0 ++ word 4 1 ++ word 8 0x1000 ++ word 8 64 ++ word 8 0 ++
    word 4 0 ++ word 2 64 ++ word 2 56 ++ word 2 1 ++ List.replicate 6 0 ++
    word 4 1 ++ word 4 5 ++ word 8 120 ++ word 8 0x1000 ++ word 8 0x1000 ++
    word 8 3 ++ word 8 8 ++ word 8 1 ++
    [0x01, 0xeb, 0xeb] : List UInt8).toArray⟩

def platform : Platform :=
  ⟨.custom "test", .sequential, Nat, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

def pc (i : Nat) (s : MachineState platform) : Nat := (s.cpus i).arch

inductive Op where
  /-- Start the second processor. -/
  | release
  /-- Jump to itself. -/
  | spin
  /-- Overwrite all memory. No certificate admits it. -/
  | erase
  deriving DecidableEq

def decode : List UInt8 → Option (Op × Nat)
  | 0x01 :: _ => some (.release, 1)
  | 0xeb :: _ => some (.spin, 1)
  | 0x00 :: _ => some (.erase, 1)
  | _ => none

def next (op : Op) (at_ : Nat) : Nat := if op = .release then at_ + 1 else at_

def isa (i : Nat) : Isa platform where
  Insn := Op
  span := 1
  decode := decode
  pc := pc i
  retire op at_ _ _ _ t := pc i t = next op at_

def domain (i : Nat) : Domain (isa i) where
  A := Unit
  holds _ _ := True
  le _ _ := true
  le_sound _ _ _ _ _ := trivial
  next (op : Op) at_ _ _ := if op = .erase then none else some [(next op at_, ())]
  next_sound := by
    intro op at_ _ _ out _ _ t eq _ _ step
    split at eq
    · contradiction
    cases eq
    exact ⟨_, List.mem_singleton.mpr rfl, step, trivial⟩

/-- Processor 0 is the boot processor; processor 1 is parked at address zero. -/
def cpu (i : Fin 2) : Processor platform where
  isa := isa i.val
  domain := domain i.val
  cert := ⟨if i = 0 then [(0x1000, ()), (0x1001, ())] else [(0x1002, ())], []⟩
  start := if i = 0 then 0x1000 else 0x1002
  reset := ()
  dormant s := i = 1 ∧ pc 1 s = 0

def code : Nat → Bool := fun a => decide (0x1000 ≤ a ∧ a < 0x1003)

def image : Image := ⟨0x1000, [⟨0x1000, ⟨#[0x01, 0xeb, 0xeb]⟩, 8, false, true⟩]⟩

set_option maxRecDepth 8000 in
theorem parsed : parse elf false = some image := by rfl

set_option maxRecDepth 4000 in
theorem checked : ∀ i, (cpu i).check image code = true := by decide

/- The second processor's certificate is rejected from any other start. -/
/-- info: false -/
#guard_msgs in
#eval check (domain 1) { image with entry := 0x1000 } code () ⟨[(0x1002, ())], []⟩

def setPc (i v : Nat) (s : MachineState platform) : MachineState platform :=
  { s with cpus := fun j => if j = i then { s.cpus j with arch := v } else s.cpus j }

theorem pc_setPc (i j v : Nat) (s : MachineState platform) :
    pc j (setPc i v s) = if j = i then v else pc j s := by
  by_cases h : j = i <;> simp [pc, setPc, h] <;> rfl

def effect (op : Op) (s : MachineState platform) : MachineState platform :=
  match op with
  | .release => if pc 1 s = 0 then setPc 1 0x1002 s else s
  | .spin => s
  | .erase => { s with memory := fun _ => 0 }

/-- A processor that is not parked retires the instruction stored at its program
    counter. -/
def machine : MachineSemantics platform where
  step s _ t := ∃ i : Fin 2, ∃ op len,
    (i = 1 → pc 1 s ≠ 0) ∧
    decode (fetch s.memory (pc i.val s) 1) = some (op, len) ∧
    t = setPc i.val (next op (pc i.val s)) (effect op s)

/-- A step of processor `i` moves only `i`, apart from releasing processor 1. -/
theorem step_pc {s t : MachineState platform} {l : Label} (h : machine.step s l t) :
    ∃ i : Fin 2, ∃ op len, (i = 1 → pc 1 s ≠ 0) ∧
      decode (fetch s.memory (pc i.val s) 1) = some (op, len) ∧
      (op ≠ .erase → t.memory = s.memory) ∧
      pc i.val t = next op (pc i.val s) ∧
      ∀ j, j ≠ i.val → pc j t = pc j s ∨ (j = 1 ∧ pc 1 s = 0 ∧ pc 1 t = 0x1002) := by
  obtain ⟨i, op, len, running, dec, rfl⟩ := h
  refine ⟨i, op, len, running, dec, fun keeps => ?_, by simp [pc_setPc], fun j other => ?_⟩
  · cases op
    · simp only [effect]
      split <;> rfl
    · rfl
    · exact (keeps rfl).elim
  rw [pc_setPc, ite_eq_right other]
  cases op
  · simp only [effect]
    split
    · rename_i parked
      by_cases one : j = 1
      · subst one
        exact Or.inr ⟨rfl, parked, by simp [pc_setPc, other]⟩
      · exact Or.inl (by rw [pc_setPc, ite_eq_right one])
    · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- A running processor which is accounted for fetches a certified instruction. -/
theorem no_erase {init s : MachineState platform} {i : Fin 2} {len : Nat}
    (joint : Joint cpu image code machine init s) (running : i = 1 → pc 1 s ≠ 0)
    (dec : decode (fetch s.memory (pc i.val s) 1) = some (.erase, len)) : False := by
  obtain ⟨sealed, status⟩ := joint
  have inside : InEntry (domain i.val) (cpu i).cert s := by
    rcases status i with ⟨one, zero⟩ | h | ⟨_, _, ⟨_, n, mem, _⟩, _⟩
    · exact (running one zero).elim
    · exact h
    · cases mem
  obtain ⟨n, mem, at_, _⟩ := inside
  change pc i.val s = n.1 at at_
  have node := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked i)).2 n mem
  unfold checkNode at node
  split at node
  · contradiction
  rename_i bytes win
  have fetched : fetch s.memory n.1 1 = bytes := sealed.fetch_eq win
  rw [at_, fetched] at dec
  change decode bytes = some (.erase, len) at dec
  split at node
  · contradiction
  rename_i op len' found
  change decode bytes = some (op, len') at found
  cases dec.symm.trans found
  simp [cpu, domain] at node

def Safe (s : MachineState platform) : Prop :=
  (0x1000 ≤ pc 0 s ∧ pc 0 s ≤ 0x1001) ∧ (pc 1 s = 0 ∨ pc 1 s = 0x1002)

theorem both_safe {before : PhysicalMemory} {init : MachineState platform}
    (memory : init.memory = load image before)
    (boot : pc 0 init = 0x1000) (parked : pc 1 init = 0) :
    ∀ s, Reachable machine init s → Safe s := by
  refine elf_bringup_safety cpu parsed checked memory ?_ ?_ ?_ ?_ ?_
  · rintro s l t _ ⟨joint, step⟩ a b _
    obtain ⟨i, op, len, running, dec, keeps, _⟩ := step_pc step
    rw [keeps]
    rintro rfl
    exact no_erase joint running dec
  · intro i s l t _ here step
    obtain ⟨_, step⟩ := step
    obtain ⟨j, op, len, running, dec, _, moved, others⟩ := step_pc step
    by_cases same : j = i
    · subst same
      refine Or.inr fun k n found => ?_
      cases dec.symm.trans found
      exact moved
    refine Or.inl ⟨?_, fun _ h => h⟩
    rcases others i.val (fun h => same (Fin.ext h.symm)) with keep | ⟨one, zero, _⟩
    · exact keep
    obtain ⟨n, mem, at_, _⟩ := here
    change pc i.val s = n.1 at at_
    have i1 : i = 1 := Fin.ext one
    subst i1
    obtain rfl := List.mem_singleton.mp mem
    change pc 1 s = 0x1002 at at_
    omega
  · intro i
    by_cases h : i = 0
    · subst h
      exact Or.inr ⟨boot, trivial⟩
    · have one : i = 1 := by omega
      exact Or.inl ⟨one, parked⟩
  · intro i s l t _ still step
    obtain ⟨one, zero⟩ := still
    subst one
    obtain ⟨_, step⟩ := step
    obtain ⟨j, op, len, running, _, _, _, others⟩ := step_pc step
    by_cases same : j = 1
    · exact (running same zero).elim
    rcases others 1 (fun h => same (Fin.ext h.symm)) with keep | ⟨_, _, woken⟩
    · exact Or.inl ⟨rfl, keep.trans zero⟩
    · exact Or.inr ⟨woken, trivial⟩
  · intro s reached joint
    -- Each certificate bounds its own processor, whether or not it has exited.
    have exits : ∀ i, (cpu i).cert.exits = [] := fun _ => rfl
    have inside : ∀ i, (cpu i).dormant s ∨ InEntry (domain i.val) (cpu i).cert s := by
      intro i
      refine (joint.2 i).imp_right fun h => h.resolve_right ?_
      rintro ⟨_, _, ⟨_, n, mem, _⟩, _⟩
      rw [exits] at mem
      cases mem
    constructor
    · rcases inside 0 with ⟨zero, _⟩ | ⟨n, mem, at_, _⟩
      · exact absurd zero (by decide)
      change pc 0 s = n.1 at at_
      change n ∈ [(0x1000, ()), (0x1001, ())] at mem
      rcases List.mem_cons.mp mem with rfl | second
      · change pc 0 s = 0x1000 at at_
        omega
      obtain rfl := List.mem_singleton.mp second
      change pc 0 s = 0x1001 at at_
      omega
    · rcases inside 1 with ⟨_, zero⟩ | ⟨n, mem, at_, _⟩
      · exact Or.inl zero
      change pc 1 s = n.1 at at_
      change n ∈ [(0x1002, ())] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact Or.inr at_

end BringupCheck
