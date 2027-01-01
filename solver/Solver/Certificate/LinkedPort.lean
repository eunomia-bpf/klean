import Solver.Certificate.LinkedImage
import Solver.Machine.Arch.PortIO
import Solver.Machine.Bus

/-! One scalar long-mode port instruction on a sequential instruction port.
The observable is the CPU request and its accepted register-bank response,
not delivery to external hardware. A blocked access cannot retire. -/
namespace Solver.Certificate.LinkedPort
open Solver.Core Solver.Machine Solver.Machine.Image Solver.Machine.Relocation
open Solver.Machine.Arch.X86 Solver.Machine.Arch.X86.PortIO
open Solver.Certificate.LinkedLeaf (text region fetch_loaded)

/-- Consume the entire proposed span, including any immediate port. -/
def decode (bs : List UInt8) : Option Instruction := do
  let (word, body) := match bs with
    | 0x66 :: rest => (true, rest)
    | _ => (false, bs)
  let b :: rest := body | none
  guard ((0xe4 <= b && b <= 0xe7) || (0xec <= b && b <= 0xef))
  let dir := if b.toNat.testBit 1 then Direction.output else .input
  let width := if !b.toNat.testBit 0 then Width.byte else if word then .word else .dword
  let op : Instruction := ⟨dir, width, rest.head?.map UInt8.toBitVec⟩
  guard (op.bytes == bs.map UInt8.toBitVec)
  return op

def request (op : Instruction) (a : State) (v : X86.Val) : Bus.Access :=
  let z := op.width.size
  let addr := (op.port a).toUInt64
  match op.dir with
  | .input => ⟨.pio, addr, z.bytes, (X86.Value.trunc z v).toNat.toUInt64, false⟩
  | .output => ⟨.pio, addr, z.bytes, (a.isa.getReg z .rax).toNat.toUInt64, true⟩

theorem event (op : Instruction) (a : State) (v : X86.Val) (i d : Nat) :
    (request op a v).event i d = op.event i a v := by
  cases op with
  | mk dir width imm => cases dir <;> simp [request, Bus.Access.event, Instruction.event]

def base (p : Platform) : Platform :=
  { p with DeviceState := Bank, BusState := Bus.Queue }

abbrev System (p : Platform) := MachineState (platform (base p))

variable {p : Platform}

def arch (s : System p) (i : CpuId) : State := (s.cpus i).arch

def update (s : System p) (d : DeviceId) (b : Bank) (q : Bus.Queue) : System p :=
  { s with devices := fun j => if j = d then b else s.devices j, bus := q }

def bus (p : Platform) (cfg : DeviceConfig) (d : DeviceId) :
    MachineSemantics (platform (base p)) where
  step s l t := ∃ i a b q, l = .vis (Bus.Access.event a i d) ∧
    Bus.issue cfg.spec (s.devices d) s.bus a = some (b, q) ∧ t = update s d b q

def finish (s : System p) (i d : Nat) (op : Instruction) (v : X86.Val)
    (b : Bank) (q : Bus.Queue) : System p :=
  replaceCpu (update s d b q) i { s.cpus i with arch := op.finish (arch s i) v }

def Exchange (cfg : DeviceConfig) (i d : Nat) (op : Instruction)
    (s : System p) (l : Label) (t : System p) : Prop :=
  ∃ v b q, Bus.issue cfg.spec (s.devices d) s.bus (request op (arch s i) v) = some (b, q) ∧
    l = .vis (op.event i (arch s i) v) ∧ t = finish s i d op v b q

/-- The entry PC delimits the instruction. Fetch is from loaded memory,
with no instruction or operand supplied to the concrete step. -/
def machine (p : Platform) (cfg : DeviceConfig) (i d pc n : Nat) :
    MachineSemantics (platform (base p)) where
  step s l t :=
    let a := arch s i
    a.isa.rip.toNat = pc ∧ a.mode = .kernel ∧ a.isa.stopped = false ∧
    match decode (fetch s.memory a.isa.rip.toNat n) with
    | none => True
    | some op => Exchange cfg i d op s l t

variable {cfg : DeviceConfig} {i d pc n : Nat} {op : Instruction} {s t : System p} {l : Label}

theorem exchange_step (h : Exchange cfg i d op s l t)
    (k : (arch s i).mode = .kernel) (live : (arch s i).isa.stopped = false) :
    (PortIO.machine (bus p cfg d) op).step s l t := by
  obtain ⟨v, b, q, issue, rfl, rfl⟩ := h
  exact ⟨i, v, update s d b q, k, live, rfl,
    ⟨i, request op (arch s i) v, b, q, by rw [event], issue, rfl⟩, rfl, rfl⟩

theorem exchange_effect (h : Exchange cfg i d op s l t) :
    t.memory = s.memory ∧
    (cfg.validBank = true → Bus.Valid cfg (s.devices d) s.bus → Bus.Valid cfg (t.devices d) t.bus) ∧
    ∃ v, l = .vis (op.event i (arch s i) v) ∧ Result op (arch s i) (arch t i) v := by
  obtain ⟨v, b, q, issue, rfl, rfl⟩ := h
  refine ⟨rfl, ?_, v, rfl, ?_⟩
  · intro ok inv
    simp only [finish, update, replaceCpu]
    exact Bus.issue_valid ok inv issue
  · simp only [arch, finish, replaceCpu, ite_true]
    exact finish_effect ..

def simulation (p : Platform) (cfg : DeviceConfig) (i d pc n : Nat) (op : Instruction) :
    ForwardSim (machine p cfg i d pc n) (PortIO.machine (bus p cfg d) op) some where
  rel s u := s = u ∧ decode (fetch s.memory pc n) = some op
  sim := by
    rintro s l t _ ⟨rfl, dec⟩ ⟨rip, k, live, h⟩
    rw [rip, dec] at h
    have e : Exchange cfg i d op s l t := h
    exact ⟨t, Steps.single (exchange_step e k live), rfl, by rw [(exchange_effect e).1, dec]⟩

def Ready (s : System p) (i pc : Nat) : Prop :=
  (arch s i).isa.rip.toNat = pc ∧ (arch s i).mode = .kernel ∧ (arch s i).isa.stopped = false

def contract (cfg : DeviceConfig) (i d pc : Nat) (op : Instruction) (s : System p) :
    Contract (platform (base p)) where
  pre u := Ready u i pc
  post u := u = s ∨ (arch u i).isa.rip.toNat ≠ pc
  rely _ _ := True
  guarantee u t := t.memory = u.memory ∧
    (cfg.validBank = true → Bus.Valid cfg (u.devices d) u.bus → Bus.Valid cfg (t.devices d) t.bus) ∧
    ∃ v, Result op (arch u i) (arch t i) v
  traceSafe tr := tr = [] ∨ ∃ v, tr = [.vis (op.event i (arch s i) v)]

/-- The fetch may fill translation caches. The contract only requires
preservation of the issuing architecture, physical bytes and bus inputs. -/
theorem contract_of_exchange {M : MachineSemantics (platform (base p))} {u : System p}
    (ready : Ready s i pc) (size : 0 < op.bytes.length ∧ op.bytes.length < 2^64)
    (atEntry : ∀ x l y, M.step x l y → (arch x i).isa.rip.toNat = pc)
    (frame : arch u i = arch s i ∧ u.memory = s.memory ∧ u.devices d = s.devices d ∧ u.bus = s.bus)
    (exactStep : ∀ l t, M.step s l t ↔ Exchange cfg i d op u l t) :
    ContractSatisfied M s (contract cfg i d pc op s) := by
  have next : ∀ l t, M.step s l t → (arch t i).isa.rip.toNat ≠ pc := by
    intro l t step
    obtain ⟨_, _, result⟩ := (exchange_effect ((exactStep l t).mp step)).2.2
    rw [result.1, frame.1, BitVec.toNat_add, BitVec.toNat_ofNat, ready.1]
    omega
  have inv : ∀ u, Reachable M s u →
      u = s ∨ (arch u i).isa.rip.toNat ≠ pc := by
    refine Reachable.invariant_induction (Inv := fun u => u = s ∨ (arch u i).isa.rip.toNat ≠ pc)
      (.inl rfl) ?_
    rintro u l t (rfl | ne) step
    · exact .inr (next l t step)
    · exact False.elim (ne (atEntry _ _ _ step))
  refine ⟨ready, ?_, inv, ?_⟩
  · intro u l t reach step
    rcases inv u reach with rfl | ne
    · obtain ⟨mem, valid, v, _, effect⟩ := exchange_effect ((exactStep l t).mp step)
      rw [frame.1] at effect
      rw [frame.2.2.1, frame.2.2.2] at valid
      exact ⟨mem.trans frame.2.1, valid, v, effect⟩
    · exact False.elim (ne (atEntry _ _ _ step))
  · intro tr t run
    cases run with
    | refl => exact .inl rfl
    | step h rest =>
      obtain ⟨v, _, _, _, eq, _⟩ := (exactStep _ _).mp h
      cases rest with
      | refl => exact .inr ⟨v, by rw [eq, frame.1]⟩
      | step h' _ => exact False.elim (next _ _ h (atEntry _ _ _ h'))

theorem verified (ready : Ready s i pc) (dec : decode (fetch s.memory pc n) = some op)
    (size : 0 < op.bytes.length ∧ op.bytes.length < 2^64) :
    ContractSatisfied (machine p cfg i d pc n) s (contract cfg i d pc op s) ∧
    ∀ l t, (machine p cfg i d pc n).step s l t ↔ Exchange cfg i d op s l t := by
  have exactStep : ∀ l t, (machine p cfg i d pc n).step s l t ↔ Exchange cfg i d op s l t := by
    intro l t
    simp only [machine, ready.1, ready.2.1, ready.2.2, dec, true_and]
  exact ⟨contract_of_exchange ready size (fun _ _ _ h => h.1)
    ⟨rfl, rfl, rfl, rfl⟩ exactStep, exactStep⟩

/-- Every accepted transaction has a concrete retirement, and every
retirement has exactly the register-bank semantics of the decoded request. -/
def Closed (pc n : Nat) (op : Instruction) (mem : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (cfg : DeviceConfig) (i d : Nat) (s : System p), Ready s i pc →
    let u := { s with memory := mem }
    (simulation p cfg i d pc n op).rel u u ∧
    ContractSatisfied (machine p cfg i d pc n) u (contract cfg i d pc op u) ∧
    ∀ l t, (machine p cfg i d pc n).step u l t ↔ Exchange cfg i d op u l t

variable {bs : List UInt8}

theorem loaded {img : Image} {fixes : List Fix}
    (layout : admissible img fixes = true) (clear : avoids (text img) fixes = true)
    (span : window img (text img) pc bs.length = some bs)
    (dec : decode bs = some op) (size : 0 < op.bytes.length ∧ op.bytes.length < 2^64)
    (mem : PhysicalMemory) : Closed pc bs.length op (load (patch img fixes) mem) := by
  intro p cfg i d s ready u
  have hit : decode (fetch u.memory pc bs.length) = some op := by
    change decode (fetch (load (patch img fixes) mem) pc bs.length) = some op
    rw [fetch_loaded layout clear span, dec]
  exact ⟨⟨rfl, hit⟩, verified (s := u) ready hit size⟩

def check (pc : Nat) (bs : List UInt8) : Bool :=
  admissible (region pc bs) [] &&
  window (region pc bs) (text (region pc bs)) pc bs.length == some bs

/-- The literal executable slice is checked unconditionally. The embedding
also holds with arbitrary resolutions of all supported relocation slots. -/
def Receipt (pc : Nat) (bs : List UInt8) (op : Instruction) : Prop :=
  op.bytes = bs.map UInt8.toBitVec ∧
  (∀ mem, Closed pc bs.length op (load (region pc bs) mem)) ∧
  ∀ file l, LinkedImage.layout file 0 = some l → LinkedImage.valid l (fun _ => 0) = true →
    LinkedImage.project l pc bs.length = some bs →
    ∀ values mem, Closed pc bs.length op (load (patch l.img (l.fixes values)) mem)

theorem replay (dec : decode bs = some op) (enc : op.bytes = bs.map UInt8.toBitVec)
    (ok : check pc bs = true) : Receipt pc bs op := by
  have size : 0 < op.bytes.length ∧ op.bytes.length < 2^64 := by
    obtain ⟨dir, width, imm⟩ := op
    cases dir <;> cases width <;> cases imm <;> simp [Instruction.bytes]
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨enc, fun mem => loaded ok.1 (by rfl) ok.2 dec size mem, ?_⟩
  intro file l _ valid span values mem
  rw [LinkedImage.valid_values l _ values] at valid
  obtain ⟨layout, clear⟩ := Bool.and_eq_true_iff.mp valid
  exact loaded layout clear span dec size mem

end Solver.Certificate.LinkedPort
