import Solver.Binary.Decode
import Solver.Isa.Jit.Elf
import Solver.ThirdParty.EDSL.ELF.Format
import Solver.Machine.Memory

/-! Locked scalar updates at linked x86-64 instruction addresses. The
sequential property concerns one fetch and ISA step in flat memory.
It makes no source attribution or claim about competing processors. -/
namespace Solver.EndToEnd.Locked
open Solver.Core Solver.Isa.Jit X86

inductive BitChange where
  | set | clear | flip

def BitChange.kind : BitChange → BitKind
  | .set => .bts | .clear => .btr | .flip => .btc

inductive Update where
  | indexed (k : BitChange) (r : GPR)
  | binary (k : X64.Alu) (src : X64.Source)
  | inc | dec
  | exchangeAdd (r : GPR)
  | compare (r : GPR)
  | setBit (n : Val)
  | clearBit (n : Val)
  | flipBit (n : Val)

structure Code where
  size : Size
  dst : Ea
  update : Update

namespace Code

def op (c : Code) : Op :=
  let d := Operand.mem c.dst
  match c.update with
  | .indexed k r => .bit k.kind c.size d (.reg r)
  | .binary k src => .bin k.kind c.size d src.operand
  | .inc => .un .inc c.size d
  | .dec => .un .dec c.size d
  | .exchangeAdd r => .xadd c.size d r
  | .compare r => .cmpxchg c.size d r
  | .setBit n => .bit .bts c.size d (.imm n)
  | .clearBit n => .bit .btr c.size d (.imm n)
  | .flipBit n => .bit .btc c.size d (.imm n)

/-- XADD in the ISA library writes its source before evaluating the
destination a second time. Require the original address to survive. -/
def stable (c : Code) : Bool :=
  match c.update with
  | .exchangeAdd r => decide (c.dst.base ≠ some r ∧ c.dst.index ≠ some r)
  | _ => true

def addr (c : Code) (s : Cpu) (n : Nat) :=
  let next := s.rip + BitVec.ofNat 64 n
  match c.update with
  | .indexed _ r => bitStringByte s c.size c.dst r false next
  | _ => c.dst.addr s next

def width (c : Code) : Size :=
  match c.update with
  | .indexed .. => .b
  | _ => c.size

def fault (c : Code) (s : Cpu) (n : Nat) : Bool :=
  match c.update with
  | .indexed .. => !canonical (c.addr s n)
  | _ => false

/-- A failed comparison leaves the bytes unchanged. -/
def result (c : Code) (s : Cpu) (n : Nat) : Option Val :=
  let z := c.size
  let old := s.readMem z (c.addr s n)
  let mask := fun i => (1 : Val) <<< ((Value.trunc z i).toNat % z.bits)
  match c.update with
  | .indexed k r =>
    if !canonical (c.addr s n) then none else
    let a := s.readMem .b (c.addr s n)
    let bit := (1 : Val) <<< ((s.getReg z r).toNat % 8)
    some (Value.trunc .b (match k with
      | .set => a ||| bit | .clear => a &&& ~~~bit | .flip => a ^^^ bit))
  | .binary k src => some (k.eval z old (s.readOperand z s.rip src.operand) s.flags.cf)
  | .inc => some (Value.trunc z (old + 1))
  | .dec => some (Value.trunc z (old - 1))
  | .exchangeAdd r => some (Value.trunc z (old + s.getReg z r))
  | .compare r =>
    if Value.trunc z (s.getReg z .rax) == Value.trunc z old then some (s.getReg z r) else none
  | .setBit i => some (Value.trunc z (old ||| mask i))
  | .clearBit i => some (Value.trunc z (old &&& ~~~(mask i)))
  | .flipBit i => some (Value.trunc z (old ^^^ mask i))

def writes (c : Code) (s : Cpu) (n : Nat) : Writes :=
  match c.result s n with
  | none => []
  | some v => X64.stores (c.addr s n) v c.width.bytes

private theorem stable_addr (e : Ea) (s : Cpu) (r : GPR) (z : Size) (v pc : Val)
    (ok : e.base ≠ some r ∧ e.index ≠ some r) :
    e.addr (s.setReg z r v) pc = e.addr s pc := by
  cases hb : e.base <;> cases hi : e.index <;>
    simp [hb, hi] at ok <;>
    simp_all [Ea.addr, Ea.offset, Cpu.setReg, Cpu.segBase, Regs.get_set_ne, Ne.symm]

set_option maxHeartbeats 2000000 in
theorem effect (c : Code) (s : Cpu) (n : Nat) (live : s.stopped = false)
    (legal : c.op.lockIllegal = false) (ok : c.stable = true) :
    let t := X86.step ⟨c.op, n⟩ s
    t.rip = (if c.fault s n then s.rip else s.rip + BitVec.ofNat 64 n) ∧
    t.stopped = c.fault s n ∧
    t.mem.read = patch s.mem.read (c.writes s n) := by
  have mem (a v : Val) (z : Size) :
      (s.mem.writeSize z a v).read = patch s.mem.read (X64.stores a v z.bytes) :=
    X64.write_bytes ..
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
  cases c with
  | mk z e u =>
    cases u with
    | binary k src =>
      cases k <;> cases src <;> exact ⟨rfl, live, mem _ _ _⟩
    | indexed k r =>
      have running : s.ms = none := by simpa [Cpu.stopped] using live
      cases k <;> cases h : canonical (bitStringByte s z e r false (s.rip + BitVec.ofNat 64 n)) <;>
        simp only [op, BitChange.kind, fault, addr, writes, result, h, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Cpu.halt, running] <;>
        first | exact ⟨rfl, live, mem _ _ .b⟩ | exact ⟨trivial, rfl, rfl⟩
    | compare r =>
      simp only [op, writes, result, addr, Cpu.readOperand, Operand.isImm,
        Bool.false_eq_true, ite_false]
      by_cases yes : (Value.trunc z (s.getReg z .rax) ==
        Value.trunc z (s.readMem z (e.addr s (s.rip + BitVec.ofNat 64 n)))) = true <;>
        simp only [yes, ite_true]
      · exact ⟨rfl, live, mem _ _ _⟩
      · exact ⟨rfl, live, rfl⟩
    | exchangeAdd r =>
      simp only [stable, decide_eq_true_eq] at ok
      simp only [op, Cpu.writeOperand, Operand.isImm, Bool.false_eq_true, ite_false,
        stable_addr e _ r z _ _ ok]
      exact ⟨rfl, live, mem _ _ _⟩
    | _ => exact ⟨rfl, live, mem _ _ _⟩

end Code

private def alu (field : Nat) : Option X64.Alu :=
  [X64.Alu.add, .or, .adc, .and, .sub, .xor].find? (fun k => k.field == field)

/-- Long mode with a single LOCK and optional REX. No legacy high
registers, segment overrides or address/operand size overrides. Reject
register destinations, spare bytes and unsupported group extensions. -/
def decode (bs : Bytes) : Option Code := do
  let 0xf0 :: body := bs | none
  let (rex, rest) := match body with
    | x :: xs => if x.toNat / 16 == 4 then (x.toNat, xs) else (0, body)
    | [] => (0, [])
  let ext := rest.head? == some 0x0f
  let opcode :: tail := (if ext then rest.drop 1 else rest) | none
  let z := X64.width (rex.testBit 3)
  let sz := if opcode.toNat % 2 == 0 then Size.b else z
  let args ← Solver.Binary.Decode.modRM none rex sz (tail.map BitVec.toNat)
  let .mem dst := args.rm | none
  let ea := { dst with lock := true }
  let imm := args.rest.map (BitVec.ofNat 8)
  let k := args.digit
  let r := GPR.ofIndex (Fin.ofNat 16 args.r)
  if ext && opcode == 0xba then
    let [x] := imm | none
    let n := x.setWidth 64
    match k with
    | 5 => return ⟨z, ea, .setBit n⟩
    | 6 => return ⟨z, ea, .clearBit n⟩
    | 7 => return ⟨z, ea, .flipBit n⟩
    | _ => none
  if !ext && (opcode == 0x80 || opcode == 0x81 || opcode == 0x83) then
    let src ← if opcode == 0x81 then do
        guard (imm.length == 4)
        let .ok v := EDSL.ELF.readNat imm 0 4 | none
        pure (X64.Source.imm (BitVec.ofNat 32 v))
      else do
        let [v] := imm | none
        pure (X64.Source.short v)
    return ⟨sz, ea, .binary (← alu k) src⟩
  guard imm.isEmpty
  if !ext && (opcode == 0xfe || opcode == 0xff) then
    guard (k < 2)
    return ⟨sz, ea, if k == 0 then .inc else .dec⟩
  guard (sz != .b || rex != 0 || k < 4)
  if ext then
    if opcode == 0xab then return ⟨z, ea, .indexed .set r⟩
    if opcode == 0xb3 then return ⟨z, ea, .indexed .clear r⟩
    if opcode == 0xbb then return ⟨z, ea, .indexed .flip r⟩
    if opcode == 0xb0 || opcode == 0xb1 then return ⟨sz, ea, .compare r⟩
    guard (opcode == 0xc0 || opcode == 0xc1)
    return ⟨sz, ea, .exchangeAdd r⟩
  guard (opcode.toNat % 8 < 2)
  return ⟨sz, ea, .binary (← alu (opcode.toNat / 8)) (.reg r)⟩

def accept (pc : Nat) (raw : List UInt8) : Bool :=
  decide (0 < raw.length ∧ raw.length ≤ 15 ∧ pc + raw.length < 2^64) &&
    match decode (raw.map UInt8.toBitVec) with
    | none => false
    | some c => (c.stable && !c.op.lockIllegal) && c.dst.lock

open Solver.Machine.Image
open Solver.Machine.Arch.X86 (retire platform)

variable {p : Platform}
abbrev State (p : Platform) := MachineState (platform p)

def cpu (s : State p) (i : CpuId) : Cpu := (s.cpus i).arch.isa

def mirror (read : Word → BitVec 8) : PhysicalMemory := fun a => UInt8.ofBitVec (read a.toBitVec)

def install (s : State p) (i : CpuId) (t : Cpu) : State p :=
  { replaceCpu s i { s.cpus i with arch := retire (s.cpus i).arch t }
    with memory := mirror t.mem.read }

@[simp] theorem cpu_install (s : State p) (i : CpuId) (t : Cpu) :
    cpu (install s i t) i = t := by simp [cpu, install, replaceCpu, retire]

/-- A proposed length selects a window, never an operation. Failed
decoding admits arbitrary post-states. Stop at the next PC. -/
def machine (p : Platform) (i : CpuId) (pc n : Nat) : MachineSemantics (platform p) where
  step s l t := l = .tau ∧ (cpu s i).rip.toNat = pc ∧ (cpu s i).stopped = false ∧
    match decode ((fetch s.memory pc n).map UInt8.toBitVec) with
    | none => True
    | some c => t = install s i (X86.step ⟨c.op, n⟩ (cpu s i))

def Ready (i : CpuId) (pc : Nat) (raw : List UInt8) (s : State p) : Prop :=
  (cpu s i).rip.toNat = pc ∧ (cpu s i).stopped = false ∧
  s.memory = mirror (cpu s i).mem.read ∧ fetch s.memory pc raw.length = raw

def Effect (i : CpuId) (n : Nat) (c : Code) (s t : State p) : Prop :=
  let a := cpu s i
  let b := cpu t i
  b.rip.toNat = (if c.fault a n then a.rip.toNat else a.rip.toNat + n) ∧
    b.stopped = c.fault a n ∧
    b.mem.read = patch a.mem.read (c.writes a n) ∧ t.memory = mirror b.mem.read ∧
    ∀ x : PhysAddr, x.toBitVec ∉ (c.writes a n).map Prod.fst → t.memory x = s.memory x

def contract (p : Platform) (i : CpuId) (pc : Nat) (raw : List UInt8) (c : Code)
    (s : State p) : Contract (platform p) where
  pre := Ready i pc raw
  post t := t = s ∨ Effect i raw.length c s t
  rely _ _ := True
  guarantee := Effect i raw.length c
  traceSafe tr := tr = [] ∨ tr = [.tau]

variable {pc : Nat} {raw : List UInt8}

/-- A single lifted edge uses the fixed operands and byte patch.
The memory view leaves other register and flag effects unspecified. -/
def graph (p : Platform) (i : CpuId) (pc n : Nat) (c : Code) : MachineSemantics (platform p) where
  step s l t := l = .tau ∧ (cpu s i).rip.toNat = pc ∧ (cpu s i).stopped = false ∧
    Effect i n c s t

def simulation {i : CpuId} {s : State p} {c : Code}
    (sat : ContractSatisfied (machine p i pc raw.length) s (contract p i pc raw c s)) :
    ForwardSim (machine p i pc raw.length) (graph p i pc raw.length c) some where
  rel u v := Reachable (machine p i pc raw.length) s u ∧ u = v
  sim := by
    rintro u l t _ ⟨hr, rfl⟩ h
    exact ⟨t, Steps.single ⟨h.1, h.2.1, h.2.2.1, sat.stepGuar u l t hr h⟩, hr.step h, rfl⟩

def Verified (pc : Nat) (raw : List UInt8) : Prop :=
  ∃ c, decode (raw.map UInt8.toBitVec) = some c ∧ c.dst.lock = true ∧ c.op.lockIllegal = false ∧
    ∀ (p : Platform) (i : CpuId) (s : State p), Ready i pc raw s →
      ContractSatisfied (machine p i pc raw.length) s (contract p i pc raw c s) ∧
      (∃ sim : ForwardSim (machine p i pc raw.length) (graph p i pc raw.length c) some,
        sim.rel s s) ∧ ∃ t, (machine p i pc raw.length).step s .tau t

theorem verified (ok : accept pc raw = true) : Verified pc raw := by
  obtain ⟨bounds, ck⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pos, _, bound⟩ := of_decide_eq_true bounds
  cases d : decode (raw.map UInt8.toBitVec) with
  | none => simp [d] at ck
  | some c =>
    simp only [d, Bool.and_eq_true, Bool.not_eq_true'] at ck
    refine ⟨c, d, ck.2, ck.1.2, ?_⟩
    intro p i s ready
    obtain ⟨start, live, same, hit⟩ := ready
    let next := X86.step ⟨c.op, raw.length⟩ (cpu s i)
    let t := install s i next
    let M := machine p i pc raw.length
    have det : ∀ l u, M.step s l u ↔ l = .tau ∧ u = t := by
      simp [M, machine, start, live, hit, d, t, next]
    have effect : Effect i raw.length c s t := by
      obtain ⟨rip, run, mem⟩ := c.effect (cpu s i) raw.length live ck.1.2 ck.1.1
      simp only [Effect, t, cpu_install]
      refine ⟨?_, run, mem, rfl, ?_⟩
      · unfold next
        rw [rip]
        split <;> try rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, start,
          Nat.mod_eq_of_lt (show raw.length < 2^64 by omega), Nat.mod_eq_of_lt bound]
      · intro x outside
        change UInt8.ofBitVec (next.mem.read x.toBitVec) = _
        unfold next
        rw [mem, patch_frame _ _ _ outside, same]
        rfl
    have stop : ∀ l u, ¬ M.step t l u := by
      intro l u h
      have run : (cpu t i).stopped = false := h.2.2.1
      have noFault := effect.2.1.symm.trans run
      have last := effect.1
      rw [noFault, ite_eq_right (by decide : ¬ false = true)] at last
      have atPC : (cpu t i).rip.toNat = pc := h.2.1
      omega
    have paths : ∀ tr u, Steps M s tr u → (tr = [] ∧ u = s) ∨ (tr = [.tau] ∧ u = t) := by
      intro tr u path
      cases path with
      | refl => exact .inl ⟨rfl, rfl⟩
      | step h rest =>
        obtain ⟨rfl, rfl⟩ := (det _ _).mp h
        cases rest with
        | refl => exact .inr ⟨rfl, rfl⟩
        | step h _ => exact (stop _ _ h).elim
    suffices sat : ContractSatisfied M s (contract p i pc raw c s) from
      ⟨sat, ⟨simulation sat, Reachable.refl s, rfl⟩, t, (det _ _).mpr ⟨rfl, rfl⟩⟩
    refine ⟨⟨start, live, same, hit⟩, ?_, ?_, ?_⟩
    · rintro u l v ⟨tr, path⟩ step
      rcases paths _ _ path with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rw [((det _ _).mp step).2]
        exact effect
      · exact (stop _ _ step).elim
    · rintro u ⟨tr, path⟩
      rcases paths _ _ path with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr effect
    · intro tr u path
      exact (paths _ _ path).imp And.left And.left

/-- An arbitrary flat store has an ISA representation. This existence
proof never enumerates addresses during certificate replay. -/
theorem represent (ram : PhysicalMemory) : ∃ m : Mem, mirror m.read = ram := by
  have aux (n : Nat) : ∃ m : Mem, ∀ a : UInt64, a.toNat < n → mirror m.read a = ram a := by
    induction n with
    | zero => exact ⟨.empty, fun a h => by omega⟩
    | succ n ih =>
      obtain ⟨m, ok⟩ := ih
      refine ⟨m.write (UInt64.ofNat n).toBitVec (ram (UInt64.ofNat n)).toBitVec, ?_⟩
      intro a lt
      by_cases h : a = UInt64.ofNat n
      · subst a
        simp [mirror]
      · have small : a.toNat < n := by
          apply Nat.lt_of_le_of_ne (by omega)
          intro same
          exact h (by rw [← same]; simp)
        have ne : a.toBitVec ≠ (UInt64.ofNat n).toBitVec := fun eq => h (congrArg UInt64.ofBitVec eq)
        unfold mirror
        rw [Mem.read_write_ne _ _ _ _ ne]
        exact ok a small
  obtain ⟨m, ok⟩ := aux (2^64)
  exact ⟨m, funext fun a => ok a a.toBitVec.isLt⟩

def Receipt (pc : Nat) (raw : List UInt8) : Prop :=
  Verified pc raw ∧
    ∀ file img, parse file false = some img →
      window img (fun _ => true) pc raw.length = some raw →
      ∀ before (p : Platform) (i : CpuId) (s : State p),
        ∃ m : Mem, let t := install s i { cpu s i with rip := BitVec.ofNat 64 pc, mem := m, ms := none }
                   t.memory = load img before ∧ Ready i pc raw t

theorem replay (ok : accept pc raw = true) : Receipt pc raw := by
  refine ⟨verified ok, ?_⟩
  intro file img parsed bytes before p i s
  obtain ⟨m, eq⟩ := represent (load img before)
  have bound : pc < 2^64 := by
    have := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    omega
  refine ⟨m, eq, ?_⟩
  simp only [Ready, cpu_install, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  refine ⟨trivial, rfl, rfl, ?_⟩
  change fetch (mirror m.read) pc raw.length = raw
  rw [eq]
  exact ((load_loaded (parse_check parsed) before).sealed _).fetch_eq bytes

open Solver.Machine.Memory (Step commit)

/-- The memory delta of a byte update matches a locked RMW transition at
an empty issuing FIFO. Other queues need not be empty. Wider transfers
cannot be represented as a sequence of independent byte transitions.
A stopped instruction stutters without issuing a memory event. -/
theorem Effect.byte_rmw {s t : State p} {i n} {c : Code}
    (effect : Effect i n c s t) (byte : c.width = .b)
    (q : Solver.Machine.Memory.State p .x86Tso)
    (same : q.memory = s.memory) (empty : q.memorySys.stores i = []) :
    let a := UInt64.ofBitVec (c.addr (cpu s i) n)
    ∃ u, (if c.fault (cpu s i) n then u = q else Step p .x86Tso q
      (.vis (.atomicRMW i a 1 (q.memory a).toUInt64 (t.memory a).toUInt64 .locked)) u) ∧
      u.memory = t.memory := by
  let a := UInt64.ofBitVec (c.addr (cpu s i) n)
  by_cases fault : c.fault (cpu s i) n = true
  · have none : c.writes (cpu s i) n = [] := by
      unfold Code.writes Code.result
      unfold Code.fault at fault
      cases h : c.update <;> simp [h] at fault
      simp [fault]
    refine ⟨q, by simp [fault], ?_⟩
    funext x
    exact (congrFun same x).trans (effect.2.2.2.2 x (by simp [none])).symm
  simp only [fault]
  refine ⟨commit q i a (t.memory a), .rmw q (by trivial) (by trivial) _ _ empty, ?_⟩
  funext x
  by_cases eq : x = a
  · simp [commit, Solver.Machine.Memory.put, eq]
  · have ne : x.toBitVec ≠ c.addr (cpu s i) n := fun h => eq (congrArg UInt64.ofBitVec h)
    have frame := effect.2.2.2.2 x (by
      unfold Code.writes
      split <;> simp [byte, X64.stores, Size.bytes, ne])
    simp [commit, Solver.Machine.Memory.put, eq, same, frame]

end Solver.EndToEnd.Locked
