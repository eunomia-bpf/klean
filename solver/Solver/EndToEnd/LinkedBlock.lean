import Solver.Isa.Jit.Elf
import Solver.Isa.Jit.Literal
import Solver.Binary.Decode
import Solver.Isa.Jit.Scalar

/-! A sequential x86-64 invocation, from a linked virtual address through
the first return or direct jump. Instruction lengths are proposals. Each
step fetches from the same byte store used by operands and the return stack.
Failed decoding permits arbitrary changes. -/
namespace Solver.EndToEnd.LinkedBlock
open Solver.Core Solver.Isa.Jit X86
open Solver.Machine.Arch.X86 (retire)
open Solver.Isa.Jit.Expansion.X64 (fetch fetch_append)

inductive Action where
  | landing
  | mov (z : Size) (dst : GPR) (src : Operand)
  | alu (z : Size) (kind : BinKind) (dst : GPR) (src : Operand)
  | lea (z : Size) (dst : GPR) (ea : Ea)
  | scalar (instruction : Op) (effect : X64.Footprint instruction)
  | exit
  | jump (disp : Val)

def Action.op : Action → Op
  | .landing => .endbr64
  | .mov z d src => .mov z (.reg d) src
  | .alu z k d r => .bin k z (.reg d) r
  | .lea z d ea => .lea z d ea
  | .scalar op _ => op
  | .exit => X64.operation .exit
  | .jump d => .jmp (.rel d)

def Action.terminal : Action → Bool
  | .exit | .jump _ => true
  | _ => false

/-- Use the same exact-slice decoder as the binary graph. Retain the
original action constructors for the common register and transfer forms. -/
def decode (bs : Bytes) : Option Action := do
  let some (.user i) := Solver.Binary.decode (bs.map UInt8.ofBitVec) | none
  match i.op with
  | .endbr64 => return .landing
  | .ret => return .exit
  | .jmp (.rel d) => return .jump d
  | .mov z (.reg d false) a => return .mov z d a
  | .bin k z (.reg d false) a => return .alu z k d a
  | .lea z d ea => return .lea z d ea
  | op => return .scalar op (← X64.footprint op)

def check : List Bytes → Bool
  | [] => true
  | x :: xs => match decode x with
    | none => false
    | some a => (!a.op.lockIllegal && a.terminal == xs.isEmpty) && check xs

def Action.run (a : Action) (n : Nat) (s : Cpu) : Cpu :=
  X86.step ⟨a.op, n⟩ s

theorem Action.frame (a : Action) (n : Nat) (s : Cpu) (live : s.stopped = false)
    (legal : a.op.lockIllegal = false) :
    (a.run n s).mem = s.mem ∧ (a.terminal = false →
      (a.run n s).rip = s.rip + BitVec.ofNat 64 n ∧ (a.run n s).stopped = false) := by
  by_cases linear : a.terminal = false
  · have effect : X64.Footprint a.op := by
      cases a with
      | landing => exact ⟨none, .landing⟩
      | mov _ d _ => exact ⟨some d, .mov⟩
      | alu _ _ d _ => exact ⟨some d, .binary⟩
      | lea _ d _ => exact ⟨some d, .lea⟩
      | scalar _ f => exact f
      | exit | jump => contradiction
    obtain ⟨mem, pc, next, _⟩ := effect.form.frame s n live legal
    exact ⟨mem, fun _ => ⟨pc, next⟩⟩
  refine ⟨?_, fun h => (linear h).elim⟩
  simp only [run, X86.step, live, legal, Bool.false_eq_true, ite_false]
  cases a <;> try contradiction
  all_goals
    simp only [op, X64.operation, Cpu.setRipChecked]
    split <;> cases h : s.ms <;> simp [Cpu.halt, h]

abbrev Block := List Bytes

def platform (p : Platform) : Platform :=
  { Solver.Machine.Arch.X86.platform p with ControlState := Block }

variable {p : Platform}
abbrev State (p : Platform) := MachineState (platform p)

def cpu (s : State p) (i : CpuId) : Cpu := (s.cpus i).arch.isa
def code (s : State p) (i : CpuId) : Block := (s.cpus i).control
def mirror (m : Mem) : PhysicalMemory := fun a => UInt8.ofBitVec (m.read a.toBitVec)

def install (s : State p) (i : CpuId) (c : Cpu) (xs : Block) : State p :=
  { replaceCpu s i { s.cpus i with arch := retire (s.cpus i).arch c, control := xs }
    with memory := mirror c.mem }

@[simp] theorem cpu_install (s : State p) (i : CpuId) (c : Cpu) (xs : Block) :
    cpu (install s i c xs) i = c := by simp [cpu, install, replaceCpu, retire]

@[simp] theorem code_install (s : State p) (i : CpuId) (c : Cpu) (xs : Block) :
    code (install s i c xs) i = xs := by simp [code, install, replaceCpu]

/-- Concrete execution uses only the proposed length. The lifted graph
uses the fixed instruction bytes at each node. Both execute the ISA step. -/
def machine (p : Platform) (i : CpuId) (concrete : Bool) : MachineSemantics (platform p) where
  step s l t := l = .tau ∧ match code s i with
    | [] => False
    | x :: xs =>
      let c := cpu s i
      match decode (if concrete then fetch c.mem c.rip x.length else x) with
      | none => True
      | some a => t = install s i (a.run x.length c) xs

def Good (s : State p) (i : CpuId) : Prop :=
  let c := cpu s i
  let xs := code s i
  s.memory = mirror c.mem ∧ check xs = true ∧
    (xs ≠ [] → c.stopped = false ∧ fetch c.mem c.rip xs.flatten.length = xs.flatten)

theorem advance {s : State p} {i : CpuId} (ok : Good s i) (more : code s i ≠ []) :
    ∃ t, (∀ l u, (machine p i true).step s l u ↔ l = .tau ∧ u = t) ∧
      (machine p i false).step s .tau t ∧ Good t i ∧
      (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory ∧
      code t i = (code s i).tail := by
  obtain ⟨mirrorEq, ck, ready⟩ := ok
  obtain ⟨live, bytes⟩ := ready more
  cases h : code s i with
  | nil => contradiction
  | cons x xs =>
    rw [h, check] at ck
    cases d : decode x with
    | none => simp [d] at ck
    | some a =>
      simp only [d, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ck
      obtain ⟨⟨legal, last⟩, tail⟩ := ck
      rw [h, List.flatten_cons, List.length_append, fetch_append] at bytes
      have size : (fetch (cpu s i).mem (cpu s i).rip x.length).length = x.length := by
        simp [fetch]
      obtain ⟨front, back⟩ := List.append_inj bytes size
      obtain ⟨mem, linear⟩ := a.frame x.length _ live legal
      refine ⟨install s i (a.run x.length (cpu s i)) xs, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [machine, h, front, d]
      · simp [machine, h, d]
      · simp only [Good, code_install, cpu_install]
        refine ⟨rfl, tail, fun ne => ?_⟩
        obtain ⟨pc, next⟩ := linear (by simp [last, ne])
        exact ⟨next, by rw [mem, pc]; exact back⟩
      · rw [cpu_install, mem]
      · change mirror (a.run x.length (cpu s i)).mem = s.memory
        rw [mem, mirrorEq]
      · simp

def simulation (p : Platform) (i : CpuId) :
    ForwardSim (machine p i true) (machine p i false) some where
  rel s t := Good s i ∧ s = t
  sim := by
    rintro s l t _ ⟨ok, rfl⟩ step
    have ne : code s i ≠ [] := fun h => by simp [machine, h] at step
    obtain ⟨u, det, lifted, next, _⟩ := advance ok ne
    obtain ⟨rfl, rfl⟩ := (det l t).mp step
    exact ⟨_, Steps.single lifted, next, rfl⟩

def contract (p : Platform) (i : CpuId) : Contract (platform p) where
  pre s := Good s i
  post s := Good s i
  rely _ _ := True
  guarantee s t := (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory
  traceSafe _ := True

theorem verified {s : State p} {i : CpuId} (ok : Good s i) :
    ContractSatisfied (machine p i true) s (contract p i) := by
  have inv : ∀ u, Reachable (machine p i true) s u → Good u i := by
    refine Reachable.invariant_induction (Inv := fun u => Good u i) ok ?_
    intro u l t good step
    have ne : code u i ≠ [] := fun h => by simp [machine, h] at step
    obtain ⟨_, det, _, next, _⟩ := advance good ne
    exact (det l t |>.mp step).2.symm ▸ next
  refine ⟨ok, ?_, inv, fun _ _ _ => trivial⟩
  intro u l t reach step
  have ne : code u i ≠ [] := fun h => by simp [machine, h] at step
  obtain ⟨_, det, _, _, mem, ram, _⟩ := advance (inv u reach) ne
  obtain ⟨_, rfl⟩ := (det l t).mp step
  exact ⟨mem, ram⟩

theorem complete {s : State p} {i : CpuId} (ok : Good s i) :
    ∃ t, Steps (machine p i true) s (List.replicate (code s i).length .tau) t ∧
      code t i = [] := by
  generalize h : code s i = xs
  induction xs generalizing s with
  | nil => exact ⟨s, .refl _, h⟩
  | cons x xs ih =>
    obtain ⟨u, det, _, next, _, _, eq⟩ := advance ok (by simp [h])
    obtain ⟨t, path, done⟩ := ih next (by rw [eq, h]; rfl)
    rw [List.length_cons, List.replicate_succ]
    exact ⟨t, .step ((det _ _).mpr ⟨rfl, rfl⟩) path, done⟩

/-- Copy the concrete executable slice over arbitrary initial data. -/
def overlay (m : Mem) (pc : Nat) : Bytes → Mem
  | [] => m
  | b :: bs => (overlay m (pc + 1) bs).write (BitVec.ofNat 64 pc) b

theorem fetched (m : Mem) (pc : Nat) (bs : Bytes) (bound : pc + bs.length ≤ 2^64) :
    fetch (overlay m pc bs) (BitVec.ofNat 64 pc) bs.length = bs := by
  induction bs generalizing pc with
  | nil => simp [fetch]
  | cons b bs ih =>
    simp only [List.length_cons] at bound
    rw [List.length_cons, Nat.add_comm, fetch_append]
    have first : ∀ v : Mem, fetch (v.write (BitVec.ofNat 64 pc) b) (BitVec.ofNat 64 pc) 1 = [b] :=
      fun v => by simp [fetch, List.range_one]
    rw [overlay, first, List.singleton_append, ← BitVec.ofNat_add]
    congr 1
    refine Eq.trans ?_ (ih (pc + 1) (by omega))
    apply List.map_congr_left
    intro j hj
    apply Mem.read_write_ne
    rw [← BitVec.ofNat_add]
    intro eq
    have hn := congrArg BitVec.toNat eq
    have hj' := List.mem_range.mp hj
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pc < 2^64 by omega),
      Nat.mod_eq_of_lt (show pc + 1 + j < 2^64 by omega)] at hn
    omega

def entry (s : State p) (i : CpuId) (pc : Nat) (xs : Block) : State p :=
  let c := cpu s i
  install s i { c with rip := BitVec.ofNat 64 pc, ms := none, mem := overlay c.mem pc xs.flatten } xs

def Closed (pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId),
    let start := entry s i pc xs
    let trace := List.replicate xs.length Label.tau
    ContractSatisfied (machine p i true) start (contract p i) ∧
    ∃ t, Steps (machine p i true) start trace t ∧
      Steps (machine p i false) start trace t ∧ code t i = []

def accept (pc : Nat) (xs : Block) : Bool :=
  (!xs.isEmpty && decide (pc + xs.flatten.length ≤ 2^64)) && check xs

theorem closed {pc : Nat} {xs : Block} (ok : accept pc xs = true) : Closed pc xs := by
  obtain ⟨⟨_, bound⟩, ck⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  intro p s i
  have good : Good (entry s i pc xs) i := by
    simp only [Good, entry, cpu_install, code_install]
    exact ⟨rfl, ck, fun _ => ⟨rfl, fetched _ _ _ (of_decide_eq_true bound)⟩⟩
  obtain ⟨t, path, done⟩ := complete good
  rw [show code (entry s i pc xs) i = xs from code_install ..] at path
  have same : ∀ tr, mapTrace some tr = tr := by
    intro tr
    induction tr <;> simp_all only [mapTrace]
  obtain ⟨u, graph, _, rfl⟩ := (simulation p i).sound_steps path
    (s₂ := entry s i pc xs) ⟨good, rfl⟩
  rw [same] at graph
  exact ⟨verified good, t, path, graph, done⟩

open Solver.Machine.Image in
/-- The contract is unconditional on the concrete slice. Its loader corollary
also applies to every larger file with this window, for any prior memory. -/
def Receipt (pc : Nat) (raw : List UInt8) (xs : Block) : Prop :=
  xs ≠ [] ∧ xs.flatten = raw.map UInt8.toBitVec ∧ Closed pc xs ∧
  ∀ file img, parse file false = some img →
    window img (fun _ => true) pc raw.length = some raw →
    ∀ before, ∀ (p : Platform) (s : State p) (i : CpuId),
      let c := cpu (entry s i pc xs) i
      X64.fetch c raw.length = (Solver.Machine.Image.fetch
        (load img before) pc raw.length).map UInt8.toBitVec

open Solver.Machine.Image in
theorem replay {pc : Nat} {raw : List UInt8} {xs : Block}
    (ok : accept pc xs = true) (bytes : xs.flatten = raw.map UInt8.toBitVec) :
    Receipt pc raw xs := by
  have valid := closed ok
  have ne : xs ≠ [] := by intro h; simp [accept, h] at ok
  refine ⟨ne, bytes, valid, ?_⟩
  intro file img parsed w before p s i
  have ready := (valid p s i).1.initPre
  change Good (entry s i pc xs) i at ready
  obtain ⟨_, _, hit⟩ := ready
  rw [show code (entry s i pc xs) i = xs from code_install ..] at hit
  have eq := (hit ne).2
  rw [bytes, List.length_map] at eq
  rw [((load_loaded (parse_check parsed) before).sealed _).fetch_eq w]
  exact eq

end Solver.EndToEnd.LinkedBlock
