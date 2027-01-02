import Solver.Isa.Jit.Elf
import Solver.Binary.LinkedCfg
import Solver.Certificate.LinkedStep

/-! A sequential x86-64 invocation, from a linked virtual address through
the first return or direct jump. Instruction lengths are proposals. Each
step fetches from the same byte store used by operands and the return stack.
Failed decoding permits arbitrary changes. -/
namespace Solver.EndToEnd.LinkedBlock
open Solver.Core Solver.Isa.Jit Solver.Binary.LinkedCfg X86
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
  | multiply16 (dst : GPR) (src : Operand) (imm : Option Val)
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
  | .multiply16 d x imm => .imulr .w d x imm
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
  | .imulr .w d x imm => some (.multiply16 d x imm)
  | .rot k z (.reg d false) (.imm8 n) => some (.rotate k z d n)
  | .nop x => some (.nop x)
  | .ret => some .exit
  | .jmp (.rel d) => some (.jump d)
  | _ => none

/-- The operand-size prefix is admitted only for a 16-bit IMUL, whose frame
follows from the shared scalar proof. -/
def isImul16 : Op → Bool
  | .imulr .w _ _ _ => true
  | _ => false

def imul16Only {α : Type} (view : Op → Option α) (op : α → Op) (bs : Bytes) : Option α :=
  (Solver.Binary.decodeAs view op (bs.map UInt8.ofBitVec)).filter (fun a => isImul16 (op a))

theorem imul16Only_exact {α : Type} {view : Op → Option α} {op : α → Op}
    {bs : Bytes} {a : α} (ok : imul16Only view op bs = some a) :
    Solver.Binary.decode (bs.map UInt8.ofBitVec) = some (.user ⟨op a, bs.length⟩) ∧
      (op a).lockIllegal = false := by
  unfold imul16Only at ok
  cases h : Solver.Binary.decodeAs view op (bs.map UInt8.ofBitVec) with
  | none => simp [h] at ok
  | some b =>
    rw [h] at ok
    simp only [Option.filter] at ok
    split at ok <;> try contradiction
    injection ok with hba
    subst hba
    simpa using Solver.Binary.decodeAs_exact h

/-- Both graph and block use the same prefix policy and exact-slice check. -/
def decodeWith {α : Type} (view : Op → Option α) (op : α → Op) (bs : Bytes) : Option α :=
  match bs with
  | [] | 0x64 :: _ | 0x65 :: _ => none
  | 0x66 :: _ => imul16Only view op bs
  | _ => Solver.Binary.decodeAs view op (bs.map UInt8.ofBitVec)

theorem decodeWith_exact {α : Type} {view : Op → Option α} {op : α → Op}
    {bs : Bytes} {a : α} (ok : decodeWith view op bs = some a) :
    Solver.Binary.decode (bs.map UInt8.ofBitVec) = some (.user ⟨op a, bs.length⟩) ∧
      (op a).lockIllegal = false := by
  unfold decodeWith at ok
  split at ok <;> try contradiction
  · exact imul16Only_exact ok
  · simpa using Solver.Binary.decodeAs_exact ok

def decode := decodeWith classify Action.op

def check : List Bytes → Bool
  | [] => true
  | x :: xs => match decode x with
    | none => false
    | some a => a.terminal == xs.isEmpty && check xs

def Action.run (a : Action) (n : Nat) (s : Cpu) : Cpu :=
  X86.step ⟨a.op, n⟩ s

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
  have scalar (d : GPR) (i : Solver.Certificate.LinkedFlow.Scalar)
      (same : a.op = i.op d) (valid : i.valid = true) :
      (a.run n s).mem = s.mem ∧ (a.terminal = false →
        (a.run n s).rip = s.rip + BitVec.ofNat 64 n ∧ (a.run n s).stopped = false) := by
    have h := Solver.Certificate.LinkedFlow.scalar_frame d i n s live (same ▸ legal) valid
    rw [run, same]
    exact ⟨h.1, fun _ => ⟨h.2.1, h.2.2.1⟩⟩
  cases a
  case scan back w d src =>
    have h := scan_frame (if back then .bsr else .bsf) (by cases back <;> simp)
      (X64.width w) (by cases w <;> simp [X64.width]) d src n s live legal
    exact ⟨h.1, fun _ => h.2⟩
  case landing => exact scalar .rax .landing rfl rfl
  case lea z d ea => exact scalar d (.addr z ea) rfl rfl
  case mov z d x => exact scalar d (.mov z false x) rfl rfl
  case alu z k d x => exact scalar d (.alu k z false x) rfl rfl
  case extend k z l d x => exact scalar d (.extend k z l x) rfl rfl
  case select c z d x => exact scalar d (.cmov c z x) rfl rfl
  case set c d => exact scalar d (.set c false) rfl rfl
  case swap w d => exact scalar d (.swap w) rfl rfl
  case unary k z d => exact scalar d (.unary k z false) rfl rfl
  case shift k z d amt => exact scalar d (.shift k z amt) rfl rfl
  case multiply w d x imm => exact scalar d (.multiply (X64.width w) x imm) rfl (by cases w <;> rfl)
  case multiply16 d x imm => exact scalar d (.multiply .w x imm) rfl rfl
  case rotate k z d amt => exact scalar d (.rotate k z amt) rfl rfl
  case nop src => exact scalar .rax (.nop src) rfl rfl
  all_goals simp only [run, X86.step, live, legal, Bool.false_eq_true, ite_false]
  case bit k z d off =>
    simp only [op, terminal]
    cases k <;> cases z <;> cases off <;>
      simp [Cpu.undefBit, Cpu.setRip, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg] <;> exact live
  case widen k => cases k <;> exact ⟨rfl, fun _ => ⟨rfl, live⟩⟩
  case flags t _ x _ | compare t _ x _ =>
    cases t <;> cases x <;> exact ⟨rfl, fun _ => ⟨rfl, live⟩⟩
  case exit =>
    simp only [op, X64.operation, terminal, Bool.true_eq_false, false_implies, and_true]
    split <;> cases h : s.ms <;> simp [Cpu.halt, h]
  case jump =>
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
export Solver.Binary.LinkedCfg (mirror mirror_fetch overlay fetched)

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
      retireAt decode c x concrete (fun a => install s i (a.run x.length c) xs) t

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
    · simp only [machine, h, retire_iff front d, implies_true]
    · simp only [machine, h, retire_iff front d, and_self]
    · simp only [Good, code_install, cpu_install]
      refine ⟨rfl, tail, fun ne => ?_⟩
      obtain ⟨pc, next⟩ := linear ne
      exact ⟨next, by rw [mem, pc]; exact back⟩
    · rw [cpu_install, mem]
    · change mirror (a.run x.length (cpu s i)).mem = s.memory
      rw [mem, mirrorEq]
    · simp

def frame (i : CpuId) (s t : State p) := (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory

theorem consumption {s t : State p} {l : Label} {i : CpuId}
    (ok : Good s i) (step : (machine p i true).step s l t) :
    Good t i ∧ frame i s t ∧ (machine p i false).step s l t ∧
      (code t i).length + 1 = (code s i).length := by
  have ne : code s i ≠ [] := fun h => by simp [machine, h] at step
  obtain ⟨_, det, lifted, next, mem, ram, tail⟩ := advance ok ne
  obtain ⟨rfl, rfl⟩ := (det _ _).mp step
  refine ⟨next, ⟨mem, ram⟩, lifted, ?_⟩
  rw [tail, List.length_tail, Nat.sub_add_cancel (List.length_pos_iff.mpr ne)]

theorem rule (p : Platform) (i : CpuId) :
    Rule (machine p i true) (machine p i false) (fun s => Good s i) (frame i) := by
  intro s l t ok step
  obtain ⟨next, same, lifted, _⟩ := consumption ok step
  exact ⟨next, same, lifted⟩

def simulation (p : Platform) (i : CpuId) := (rule p i).simulation

def contract (p : Platform) (i : CpuId) : Contract (platform p) :=
  ⟨fun s => Good s i, fun s => Good s i, fun _ _ => True, frame i, fun _ => True⟩

theorem verified {s : State p} {i : CpuId} (ok : Good s i) :
    ContractSatisfied (machine p i true) s (contract p i) :=
  (rule p i).verified ok ok (fun _ h => h) (fun _ _ _ => trivial)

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

def entry (s : State p) (i : CpuId) (pc : Nat) (xs : Block) : State p :=
  let c := cpu s i
  install s i { c with rip := BitVec.ofNat 64 pc, ms := none, mem := overlay c.mem pc xs.flatten } xs

def accept (pc : Nat) (xs : Block) : Bool :=
  (!xs.isEmpty && decide (pc + xs.flatten.length ≤ 2^64)) && check xs

/-- A trace from a good state accounts for every recorded instruction. -/
theorem Good.steps {s t : State p} {i : CpuId} {tr : Trace} (ok : Good s i)
    (path : Steps (machine p i true) s tr t) :
    Good t i ∧ tr.length + (code t i).length = (code s i).length ∧
      (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory := by
  induction path with
  | refl => exact ⟨ok, by simp, rfl, rfl⟩
  | step first _ ih =>
    obtain ⟨next, ⟨mem, ram⟩, _, cost⟩ := consumption ok first
    obtain ⟨good, count, mem', ram'⟩ := ih next
    exact ⟨good, by rw [List.length_cons, Nat.succ_add, count]; exact cost, mem'.trans mem, ram'.trans ram⟩

/-- Exact remaining count gives both progress and absence of extra steps. -/
theorem Good.finish {t : State p} {i : CpuId} {n total : Nat} (ok : Good t i)
    (count : n + (code t i).length = total) :
    n ≤ total ∧ (n < total → ∃ u, (machine p i true).step t .tau u) ∧
    (n = total → ∀ l u, ¬ (machine p i true).step t l u) := by
  refine ⟨by omega, fun short => ?_, fun full l u step => ?_⟩
  · obtain ⟨u, det, _⟩ := advance ok (fun h => by simp [h] at count; omega)
    exact ⟨u, (det _ _).mpr ⟨rfl, rfl⟩⟩
  · have done : code t i = [] := List.length_eq_zero_iff.mp (by omega)
    simp [machine, done] at step

/-- Bound the concrete execution from the supplied state, keeping its memory intact. -/
def BoundedFrom (s : State p) (i : CpuId) (n : Nat) : Prop :=
  ∀ (tr : Trace) (t : State p), Steps (machine p i true) s tr t →
    tr.length ≤ n ∧ t.memory = s.memory ∧
    (tr.length < n → ∃ l u, (machine p i true).step t l u) ∧
    (tr.length = n → ∀ l u, ¬ (machine p i true).step t l u)

theorem Good.bounded {s : State p} {i : CpuId} (ok : Good s i) :
    BoundedFrom s i (code s i).length := by
  intro tr t path
  obtain ⟨good, count, _, ram⟩ := ok.steps path
  obtain ⟨le, more, done⟩ := good.finish count
  exact ⟨le, ram, fun lt => ⟨.tau, more lt⟩, done⟩

end Solver.EndToEnd.LinkedBlock
