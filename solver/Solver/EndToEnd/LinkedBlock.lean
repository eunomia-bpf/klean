import Solver.Isa.Jit.Elf
import Solver.Isa.Jit.Literal
import Solver.ThirdParty.EDSL.ELF.Format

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
  | .exit => X64.operation .exit
  | .jump d => .jmp (.rel d)

def Action.terminal : Action → Bool
  | .exit | .jump _ => true
  | _ => false

private def field (n : Nat) (bs : Bytes) : Option Val := do
  guard (bs.length == n)
  let .ok v := EDSL.ELF.readNat bs 0 n | none
  return BitVec.ofNat 64 v

private def signed (n : Nat) (bs : Bytes) : Option Val := do
  return ((← field n bs).setWidth (8 * n)).signExtend 64

private def reg (lo hi : Nat) : GPR := GPR.ofIndex (Fin.ofNat 16 (lo % 8 + hi % 2 * 8))

private def arithmetic (group : Nat) : Option BinKind :=
  [BinKind.add, .or, .adc, .sbb, .and, .sub, .xor, .cmp][group]?

/-- Consume the addressing bytes, leaving any immediate for the opcode.
With mod 00, base 5 in a SIB means no base, unlike r/m 5 without SIB. -/
private def operand (m rex : Nat) (xs : Bytes) : Option (Operand × Bytes) := do
  let mode := m / 64
  if mode == 3 then return (.reg (reg m rex), xs)
  let sib := m % 8 == 4
  let (base, index, scale, tail) ← if sib then do
    let h :: rest := xs | none
    let idx := reg (h.toNat / 8) (rex / 2)
    let scale ← [Scale.s1, .s2, .s4, .s8][h.toNat / 64]?
    pure (h.toNat % 8, if idx == .rsp then none else some idx, scale, rest)
  else pure (m % 8, none, Scale.s1, xs)
  let special := mode == 0 && base == 5
  let n := if mode == 1 then 1 else if mode == 2 || special then 4 else 0
  let disp ← if n == 0 then some 0 else signed n (tail.take n)
  let ea : Ea := if special && !sib then { ripRel := true, disp } else
    { base := if special then none else some (reg base rex),
      index, scale, disp }
  return (.mem ea, tail.drop n)

private def bitKind (code : Nat) : Option BitKind :=
  [BitKind.bt, .bts, .btr, .btc][code]?

private def extended (rex : Nat) (z : Size) (args : Bytes) : Option Action := do
  if let [op] := args then
    guard (op.toNat / 8 == 0xc8 / 8)
    return .swap (rex.testBit 3) (reg op.toNat rex)
  let op :: m :: rest := args | none
  let (src, tail) ← operand m.toNat rex rest
  let dst := reg (m.toNat / 8) (rex / 4)
  -- Bit operations with a register destination never address memory through the offset.
  if op == 0xba then
    let [n] := tail | none
    guard (m.toNat ≥ 192 && m.toNat / 8 % 8 ≥ 4)
    return .bit (← bitKind (m.toNat / 8 % 8 - 4)) z (reg m.toNat rex) (.imm (← field 1 [n]))
  guard tail.isEmpty
  if op == 0xa3 || op == 0xab || op == 0xb3 || op == 0xbb then
    guard (m.toNat ≥ 192)
    return .bit (← bitKind ((op.toNat - 0xa3) / 8)) z (reg m.toNat rex) (.reg dst)
  if op == 0xbc || op == 0xbd then
    return .scan (op == 0xbd) (rex.testBit 3) dst src
  let low := rex != 0 || m.toNat < 192 || m.toNat % 8 < 4
  if op.toNat / 16 == 9 then
    guard (m.toNat ≥ 192 && low)
    return .set (← Cc.all[op.toNat % 16]?) (reg m.toNat rex)
  if op.toNat / 16 == 4 then
    return .select (← Cc.all[op.toNat % 16]?) z dst src
  guard (op == 0xb6 || op == 0xb7 || op == 0xbe || op == 0xbf)
  let byte := !op.toNat.testBit 0
  guard (!byte || low)
  return .extend (if op.toNat.testBit 3 then .sign else .zero) z
    (if byte then .b else .w) dst src

/-- A single optional REX. Legacy high-byte registers, segment overrides
and operand/address size prefixes are rejected. Consume the exact span. -/
def decode (bs : Bytes) : Option Action := do
  match bs with
  | [0xf3, 0x0f, 0x1e, 0xfa] => return .landing
  | [0xc3] => return .exit
  | [0x98] => return .widen .cwde
  | [0x48, 0x98] => return .widen .cdqe
  | [0x99] => return .widen .cdq
  | [0x48, 0x99] => return .widen .cqo
  | 0xe9 :: rest => return .jump (← signed 4 rest)
  | 0xeb :: rest => return .jump (← signed 1 rest)
  | _ =>
    let (rex, body) := match bs with
      | h :: t => if h.toNat / 16 == 4 then (h.toNat, t) else (0, bs)
      | [] => (0, [])
    let op :: args := body | none
    let z := X64.width (rex.testBit 3)
    if op.toNat / 8 == 0xb8 / 8 then
      return .mov z (reg op.toNat rex) (.imm (← field z.bytes args))
    if op.toNat / 8 == 0xb0 / 8 then
      guard (rex != 0 || op.toNat % 8 < 4)
      return .mov .b (reg op.toNat rex) (.imm (← field 1 args))
    if op == 0x0f then return ← extended rex z args
    if op.toNat < 64 && (op.toNat % 8 == 4 || op.toNat % 8 == 5) then
      let byte := op.toNat % 8 == 4
      let v ← signed (if byte then 1 else 4) args
      return .alu (if byte then .b else z) (← arithmetic (op.toNat / 8)) .rax (.imm v)
    if op == 0xa8 || op == 0xa9 then
      let v ← signed (if op == 0xa8 then 1 else 4) args
      return .alu (if op == 0xa8 then .b else z) .test .rax (.imm v)
    let m :: rest := args | none
    let (src, tail) ← operand m.toNat rex rest
    let group := m.toNat / 8 % 8
    let r := reg group (rex / 4)
    let b := reg m.toNat rex
    let direct := m.toNat ≥ 192
    let byte := !op.toNat.testBit 0
    let size := if byte then Size.b else z
    let low := !byte || rex != 0 || !direct || m.toNat % 8 < 4
    if op == 0x80 || op == 0x81 || op == 0x83 then
      guard low
      let imm ← signed (if op == 0x81 then 4 else 1) tail
      if group == 7 then return .flags false size src imm
      guard direct
      return .alu size (← arithmetic group) b (.imm imm)
    if op == 0xf6 || op == 0xf7 then
      guard low
      if group == 0 then return .flags true size src (← signed (if byte then 1 else 4) tail)
      guard (direct && tail.isEmpty && (group == 2 || group == 3))
      return .unary (if group == 2 then .not else .neg) size b
    if op == 0xc6 || op == 0xc7 then
      guard (low && direct && group == 0)
      return .mov size b (.imm (← signed (if byte then 1 else 4) tail))
    if op == 0xc1 || op == 0xd1 || op == 0xd3 then
      guard direct
      let k ← match group with
        | 4 => some ShiftKind.shl
        | 5 => some ShiftKind.shr
        | 7 => some ShiftKind.sar
        | _ => none
      if op == 0xc1 then
        let [n] := tail | none
        return .shift k z b (.imm8 n)
      guard tail.isEmpty
      return .shift k z b (if op == 0xd1 then .imm8 1 else .cl)
    guard tail.isEmpty
    if op == 0xff && direct && group < 2 then
      return .unary (if group == 0 then .inc else .dec) z b
    if op == 0x63 && rex.testBit 3 then return .extend .sign .q .d r src
    if op == 0x8d then
      let .mem ea := src | none
      return .lea z r ea
    guard (low && (!byte || rex != 0 || group < 4))
    if op == 0x8a || op == 0x8b then return .mov size r src
    if op == 0x84 || op == 0x85 then return .compare true size src r
    if op == 0x38 || op == 0x39 then return .compare false size src r
    if op == 0x88 || op == 0x89 then
      guard direct
      return .mov size b (.reg r)
    let k ← arithmetic (op.toNat / 8)
    if op.toNat % 8 < 2 && direct then return .alu size k b (.reg r)
    guard (op.toNat % 8 == 2 || op.toNat % 8 == 3)
    return .alu size k r src

def check : List Bytes → Bool
  | [] => true
  | x :: xs => match decode x with
    | none => false
    | some a => (!a.op.lockIllegal && a.terminal == xs.isEmpty) && check xs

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
  by_cases other : ∃ back w d src, a = .scan back w d src
  · obtain ⟨back, w, d, src, rfl⟩ := other
    obtain ⟨mem, next⟩ := scan_frame (if back then .bsr else .bsf) (by cases back <;> simp)
      (X64.width w) (by cases w <;> simp [X64.width]) d src n s live legal
    exact ⟨mem, fun _ => next⟩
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
  | jump d =>
    simp only [op, Cpu.setRipChecked, terminal, Bool.true_eq_false, false_implies, and_true]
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
