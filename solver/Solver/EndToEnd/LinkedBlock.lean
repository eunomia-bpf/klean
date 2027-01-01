import Solver.Isa.Jit.Elf
import Solver.Isa.Jit.Literal
import Solver.Binary.BlockLift
import Solver.Certificate.LinkedStep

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
  | extend (kind : MovxKind) (dstSize srcSize : Size) (dst : GPR) (src : Operand)
  | flags (test : Bool) (z : Size) (lhs : Operand) (rhs : Val)
  | compare (test : Bool) (z : Size) (lhs : Operand) (rhs : GPR)
  | set (cc : Cc) (dst : GPR)
  | select (cc : Cc) (z : Size) (dst : GPR) (src : Operand)
  | unary (k : UnKind) (z : Size) (dst : GPR)
  | shift (k : ShiftKind) (z : Size) (dst : GPR) (amt : ShiftAmt)
  | bit (k : BitKind) (z : Size) (dst : GPR) (off : Operand)
  | scan (backward wide : Bool) (dst : GPR) (src : Operand)
  | swap (wide : Bool) (dst : GPR)
  | widen (k : CextKind)
  | multiply (wide : Bool) (dst : GPR) (src : Operand) (imm : Option Val)
  | rotate (k : RotKind) (z : Size) (dst : GPR) (amt : BitVec 8)
  | nop (src : Option Operand)
  | exit
  | jump (disp : Val)

def Action.op : Action → Op
  | .landing => .endbr64
  | .mov z d src => .mov z (.reg d) src
  | .alu z k d r => .bin k z (.reg d) r
  | .lea z d ea => .lea z d ea
  | .extend k dst src r x => .movx k dst src r x
  | .flags t z x v => .bin (if t then .test else .cmp) z x (.imm v)
  | .compare t z x r => .bin (if t then .test else .cmp) z x (.reg r)
  | .set cc d => .setcc cc (.reg d)
  | .select cc z d src => .cmov cc z d src
  | .unary k z d => .un k z (.reg d)
  | .shift k z d amt => .shift k z (.reg d) amt
  | .bit k z d off => .bit k z (.reg d) off
  | .scan back w d src => .bitcnt (if back then .bsr else .bsf) (X64.width w) d src
  | .swap w d => .bswap (X64.width w) d
  | .widen k => .cext k
  | .multiply w d x imm => .imulr (X64.width w) d x imm
  | .rotate k z d n => .rot k z (.reg d) (.imm8 n)
  | .nop x => .nop x
  | .exit => X64.operation .exit
  | .jump d => .jmp (.rel d)

def Action.terminal : Action → Bool
  | .exit | .jump _ => true
  | _ => false

/-- Restrict the shared decoder to the register-only write fragment.
Legacy high bytes are outside this fragment, including source operands. -/
def classify : Op → Option Action
  | .endbr64 => some .landing
  | .mov _ _ (.reg _ true) | .movx _ _ _ _ (.reg _ true)
  | .bin _ _ _ (.reg _ true) | .bin _ _ (.reg _ true) _ => none
  | .mov z (.reg d false) x => some (.mov z d x)
  | .bin k z (.reg d false) x => some (.alu z k d x)
  | .bin .cmp z x (.imm v) => some (.flags false z x v)
  | .bin .test z x (.imm v) => some (.flags true z x v)
  | .bin .cmp z x (.reg r false) => some (.compare false z x r)
  | .bin .test z x (.reg r false) => some (.compare true z x r)
  | .lea z d ea => some (.lea z d ea)
  | .movx k z small d x => some (.extend k z small d x)
  | .setcc cc (.reg d false) => some (.set cc d)
  | .cmov cc z d x => some (.select cc z d x)
  | .un k z (.reg d false) => some (.unary k z d)
  | .shift k z (.reg d false) n => some (.shift k z d n)
  | .bit k z (.reg d false) x => some (.bit k z d x)
  | .bitcnt .bsf z d x => some (.scan false (z == .q) d x)
  | .bitcnt .bsr z d x => some (.scan true (z == .q) d x)
  | .bswap z d => some (.swap (z == .q) d)
  | .cext k => some (.widen k)
  | .imulr .d d x imm => some (.multiply false d x imm)
  | .imulr .q d x imm => some (.multiply true d x imm)
  | .rot k z (.reg d false) (.imm8 n) => some (.rotate k z d n)
  | .nop x => some (.nop x)
  | .ret => some .exit
  | .jmp (.rel d) => some (.jump d)
  | _ => none

/-- Both graph and block use the same prefix policy and exact-slice check.
FS and GS overrides are admitted. The action classification still decides the
destination, so a segment prefix does not admit a memory store. -/
def decodeWith {α : Type} (view : Op → Option α) (op : α → Op) (bs : Bytes) : Option α :=
  match bs with
  | [] | 0x66 :: _ => none
  | _ => Solver.Binary.decodeAs view op (bs.map UInt8.ofBitVec)

theorem decodeWith_exact {α : Type} {view : Op → Option α} {op : α → Op}
    {bs : Bytes} {a : α} (ok : decodeWith view op bs = some a) :
    Solver.Binary.decode (bs.map UInt8.ofBitVec) = some (.user ⟨op a, bs.length⟩) ∧
      (op a).lockIllegal = false := by
  unfold decodeWith at ok
  split at ok <;> try contradiction
  simpa only [List.length_map] using Solver.Binary.decodeAs_exact ok

def decode := decodeWith classify Action.op

/-- No store form is classified, whatever the effective address or segment. -/
theorem classify_store (z : Size) (ea : Ea) (x : Operand) :
    classify (.mov z (.mem ea) x) = none ∧
    (∀ k, k ≠ .cmp → k ≠ .test → classify (.bin k z (.mem ea) x) = none) ∧
    (∀ k, classify (.un k z (.mem ea)) = none) := by
  refine ⟨?_, fun k hc ht => ?_, fun _ => ?_⟩
  · rcases x with ⟨_, _ | _⟩ | _ | _ <;> rfl
  · cases k <;> first | contradiction | (rcases x with ⟨_, _ | _⟩ | _ | _ <;> rfl)
  · simp [classify]

def check : List Bytes → Bool
  | [] => true
  | x :: xs => match decode x with
    | none => false
    | some a => a.terminal == xs.isEmpty && check xs

def Action.run (a : Action) (n : Nat) (s : Cpu) : Cpu :=
  X86.step ⟨a.op, n⟩ s

/-- A load through FS or GS reads at that segment's base plus the effective
offset, at the width of the instruction. -/
theorem Action.segment_load (z : Size) (dst : GPR) (ea : Ea) (sg : Seg) (n : Nat) (s : Cpu)
    (live : s.stopped = false) (over : ea.seg = some sg)
    (legal : (Action.mov z dst (.mem ea)).op.lockIllegal = false) :
    ((Action.mov z dst (.mem ea)).run n s) =
      (s.setReg z dst (s.readMem z (s.segBase (some sg) +
        ea.offset s (s.rip + BitVec.ofNat 64 n)))).setRip (s.rip + BitVec.ofNat 64 n) := by
  have unlocked : (Op.mov z (.reg dst) (.mem ea)).lockIllegal = false := legal
  simp only [run, X86.step, live, unlocked, Bool.false_eq_true, ite_false, op, Cpu.readOperand,
    Ea.addr, over, wellFormed2, Operand.isMem, Bool.false_and, Bool.not_false,
    Bool.not_true, Cpu.writeOperand]

private theorem scan_frame (k : BitCntKind) (hk : k = .bsf ∨ k = .bsr) (z : Size) (hz : z = .d ∨ z = .q)
    (d : GPR) (src : Operand) (n : Nat) (s : Cpu) (live : s.stopped = false)
    (legal : (Op.bitcnt k z d src).lockIllegal = false) :
    (X86.step ⟨.bitcnt k z d src, n⟩ s).mem = s.mem ∧
    (X86.step ⟨.bitcnt k z d src, n⟩ s).rip = s.rip + BitVec.ofNat 64 n ∧
    (X86.step ⟨.bitcnt k z d src, n⟩ s).stopped = false := by
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
  rcases hk with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp only [bitcntEncodable, Bool.false_eq_true, ite_false, bitScanStep] <;>
    (repeat' split) <;> first
      | (rename_i h; exact absurd h (by decide))
      | (simp [Cpu.undefBit, Cpu.setRip, Cpu.setFlags, Cpu.setReg] <;> exact live)

theorem Action.frame (a : Action) (n : Nat) (s : Cpu) (live : s.stopped = false)
    (legal : a.op.lockIllegal = false) :
    (a.run n s).mem = s.mem ∧ (a.terminal = false →
      (a.run n s).rip = s.rip + BitVec.ofNat 64 n ∧ (a.run n s).stopped = false) := by
  by_cases other : ∃ back w d src, a = .scan back w d src
  · obtain ⟨back, w, d, src, rfl⟩ := other
    obtain ⟨mem, next⟩ := scan_frame (if back then .bsr else .bsf) (by cases back <;> simp)
      (X64.width w) (by cases w <;> simp [X64.width]) d src n s live legal
    exact ⟨mem, fun _ => next⟩
  have scalar (d : GPR) (i : Solver.Certificate.LinkedFlow.Scalar)
      (same : a.op = i.op d) (valid : i.valid = true) :
      (a.run n s).mem = s.mem ∧ (a.terminal = false →
        (a.run n s).rip = s.rip + BitVec.ofNat 64 n ∧ (a.run n s).stopped = false) := by
    have h := Solver.Certificate.LinkedFlow.scalar_frame d i n s live (same ▸ legal) valid
    rw [run, same]
    exact ⟨h.1, fun _ => ⟨h.2.1, h.2.2.1⟩⟩
  by_cases shared : (∃ w d src imm, a = .multiply w d src imm) ∨
      (∃ k z d amt, a = .rotate k z d amt) ∨ ∃ src, a = .nop src
  · rcases shared with ⟨w, d, src, imm, rfl⟩ | ⟨k, z, d, amt, rfl⟩ | ⟨src, rfl⟩
    · exact scalar d (.multiply (X64.width w) src imm) rfl (by cases w <;> rfl)
    · exact scalar d (.rotate k z amt) rfl rfl
    · exact scalar .rax (.nop src) rfl rfl
  simp only [run, X86.step, live, legal, Bool.false_eq_true, ite_false]
  cases a with
  | landing => exact ⟨rfl, fun _ => ⟨rfl, live⟩⟩
  | lea z d ea => exact ⟨rfl, fun _ => ⟨rfl, live⟩⟩
  | mov z d src => exact ⟨rfl, fun _ => ⟨rfl, live⟩⟩
  | alu z k d r => cases k <;> exact ⟨rfl, fun _ => ⟨rfl, live⟩⟩
  | extend | select | set => exact ⟨rfl, fun _ => ⟨rfl, live⟩⟩
  | bit k z d off =>
    simp only [op, terminal]
    cases k <;> cases z <;> cases off <;>
      simp [Cpu.undefBit, Cpu.setRip, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg] <;> exact live
  | scan back w d src => exact (other ⟨back, w, d, src, rfl⟩).elim
  | swap w => cases w <;> exact ⟨rfl, fun _ => ⟨rfl, live⟩⟩
  | widen k => cases k <;> exact ⟨rfl, fun _ => ⟨rfl, live⟩⟩
  | flags t z x v | compare t z x v =>
    cases t <;> cases x <;> exact ⟨rfl, fun _ => ⟨rfl, live⟩⟩
  | unary k z d => cases k <;> exact ⟨rfl, fun _ => ⟨rfl, live⟩⟩
  | shift k z d amt =>
    cases amt <;> cases k <;> simp only [op] <;> split <;> exact ⟨rfl, fun _ => ⟨rfl, live⟩⟩
  | exit =>
    simp only [op, X64.operation, terminal, Bool.true_eq_false, false_implies, and_true]
    split <;> cases h : s.ms <;> simp [Cpu.halt, h]
  | multiply w d src imm => exact (shared (.inl ⟨w, d, src, imm, rfl⟩)).elim
  | rotate k z d amt => exact (shared (.inr (.inl ⟨k, z, d, amt, rfl⟩))).elim
  | nop src => exact (shared (.inr (.inr ⟨src, rfl⟩))).elim
  | jump d =>
    simp only [op, Cpu.setRipChecked, terminal, Bool.true_eq_false, false_implies, and_true]
    split <;> cases h : s.ms <;> simp [Cpu.halt, h]

abbrev Block := List Bytes

/-- Once the port supplies the first window, both direct and translated
execution retire the same instruction and inherit the same tail check. -/
theorem checked_head {x : Bytes} {xs : Block} {c : Cpu}
    (ck : check (x :: xs) = true) (live : c.stopped = false) :
    ∃ a, decode x = some a ∧ check xs = true ∧ (a.run x.length c).mem = c.mem ∧
      (xs ≠ [] → (a.run x.length c).rip = c.rip + BitVec.ofNat 64 x.length ∧
        (a.run x.length c).stopped = false) := by
  rw [check] at ck
  cases h : decode x with
  | none => simp [h] at ck
  | some a =>
    simp only [h, Bool.and_eq_true, beq_iff_eq] at ck
    obtain ⟨mem, linear⟩ := a.frame x.length c live (decodeWith_exact h).2
    exact ⟨a, rfl, ck.2, mem, fun ne => linear (ck.1.trans (List.isEmpty_eq_false_iff.mpr ne))⟩

theorem split_fetch {m : Mem} {pc : Val} {x y : Bytes}
    (hit : fetch m pc (x ++ y).length = x ++ y) :
    fetch m pc x.length = x ∧ fetch m (pc + BitVec.ofNat 64 x.length) y.length = y := by
  rw [List.length_append, fetch_append] at hit
  exact List.append_inj hit (by simp [fetch])

def platform (p : Platform) : Platform :=
  { Solver.Machine.Arch.X86.platform p with ControlState := Block }

variable {p : Platform}
abbrev State (p : Platform) := MachineState (platform p)

def cpu (s : State p) (i : CpuId) : Cpu := (s.cpus i).arch.isa
def code (s : State p) (i : CpuId) : Block := (s.cpus i).control
def mirror (m : Mem) : PhysicalMemory := fun a => UInt8.ofBitVec (m.read a.toBitVec)

theorem mirror_fetch (m : Mem) (pc n : Nat) :
    Solver.Isa.Jit.Expansion.X64.fetch m (BitVec.ofNat 64 pc) n =
      (Solver.Machine.Image.fetch (mirror m) pc n).map UInt8.toBitVec := by
  induction n generalizing pc with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm n 1, fetch_append, ← BitVec.ofNat_add, ih, Nat.add_comm 1 n, Solver.Machine.Image.fetch]
    simp [Solver.Isa.Jit.Expansion.X64.fetch, List.range_one, mirror]
    rfl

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
    rw [h] at ck
    obtain ⟨a, d, tail, mem, linear⟩ := checked_head ck live
    rw [h, List.flatten_cons] at bytes
    obtain ⟨front, back⟩ := split_fetch bytes
    refine ⟨install s i (a.run x.length (cpu s i)) xs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [machine, h, front, d]
    · simp [machine, h, d]
    · simp only [Good, code_install, cpu_install]
      refine ⟨rfl, tail, fun ne => ?_⟩
      obtain ⟨pc, next⟩ := linear ne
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
  refine Solver.Binary.checked_execution ok (fun _ h => h) (fun _ => trivial) ?_
  intro u l t good step
  have ne : code u i ≠ [] := fun h => by simp [machine, h] at step
  obtain ⟨_, det, _, next, mem, ram, _⟩ := advance good ne
  obtain ⟨_, rfl⟩ := (det l t).mp step
  exact ⟨next, mem, ram⟩

theorem complete_of_tail {M : MachineSemantics (platform p)} {s : State p} {i : CpuId}
    {inv : State p → Prop} (ok : inv s)
    (one : ∀ u, inv u → code u i ≠ [] →
      ∃ t, M.step u .tau t ∧ inv t ∧ code t i = (code u i).tail) :
    ∃ t, Steps M s (List.replicate (code s i).length .tau) t ∧ code t i = [] := by
  generalize h : code s i = xs
  induction xs generalizing s with
  | nil => exact ⟨s, .refl _, h⟩
  | cons x xs ih =>
    obtain ⟨u, step, next, eq⟩ := one s ok (by simp [h])
    obtain ⟨t, path, done⟩ := ih next (by rw [eq, h]; rfl)
    rw [List.length_cons, List.replicate_succ]
    exact ⟨t, .step step path, done⟩

theorem complete {s : State p} {i : CpuId} (ok : Good s i) :
    ∃ t, Steps (machine p i true) s (List.replicate (code s i).length .tau) t ∧
      code t i = [] := by
  apply complete_of_tail (inv := fun u => Good u i) ok
  intro u good ne
  obtain ⟨t, det, _, next, _, _, eq⟩ := advance good ne
  exact ⟨t, (det _ _).mpr ⟨rfl, rfl⟩, next, eq⟩

/-- The same concrete and lifted trace applies to an overlaid entry or a
target reached through a pointer in the loaded store. -/
theorem Good.execution {s : State p} {i : CpuId} (ok : Good s i) :
    ∃ t, Steps (machine p i true) s (List.replicate (code s i).length .tau) t ∧
      Steps (machine p i false) s (List.replicate (code s i).length .tau) t ∧ code t i = [] := by
  obtain ⟨t, path, done⟩ := complete ok
  obtain ⟨_, graph, _, rfl⟩ := Solver.Binary.replay_steps (simulation p i) path (s₂ := s) ⟨ok, rfl⟩
  exact ⟨t, path, graph, done⟩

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
  refine ⟨verified good, ?_⟩
  have run := good.execution
  rw [show code (entry s i pc xs) i = xs from code_install ..] at run
  exact run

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
theorem entry_loaded {pc : Nat} {raw : List UInt8} {xs : Block}
    (bound : pc + xs.flatten.length ≤ 2^64) (bytes : xs.flatten = raw.map UInt8.toBitVec)
    (s : State p) (i : CpuId) {file img} (parsed : parse file false = some img)
    (w : window img (fun _ => true) pc raw.length = some raw) (before : PhysicalMemory) :
    X64.fetch (cpu (entry s i pc xs) i) raw.length =
      (Solver.Machine.Image.fetch (load img before) pc raw.length).map UInt8.toBitVec := by
  rw [((load_loaded (parse_check parsed) before).sealed _).fetch_eq w, ← bytes,
    ← show xs.flatten.length = raw.length by rw [bytes, List.length_map]]
  simp only [entry, cpu_install]
  exact fetched _ _ _ bound

open Solver.Machine.Image in
theorem replay {pc : Nat} {raw : List UInt8} {xs : Block}
    (ok : accept pc xs = true) (bytes : xs.flatten = raw.map UInt8.toBitVec) :
    Receipt pc raw xs := by
  have ne : xs ≠ [] := by intro h; simp [accept, h] at ok
  refine ⟨ne, bytes, closed ok, ?_⟩
  intro file img parsed w before p s i
  exact entry_loaded (of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).2) bytes s i parsed w before

end Solver.EndToEnd.LinkedBlock
