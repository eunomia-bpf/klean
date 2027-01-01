import Solver.Isa.Jit.Packed

/-! Complete scalar leaves in a fixed-address executable. Proposed widths
are checked against the entire encoding. Instruction fetch uses loaded
memory at the live RIP. Data reads use the upstream total byte store.
No interrupts, text rewriting, CET enforcement or translation faults. -/
namespace Solver.Isa.Jit.Elf.Leaf
open Solver.Core Solver.Machine.Image Solver.Machine.Arch.X86 _root_.X86

inductive Scalar where
  | landing
  | mov (sz : Size) (dst : GPR) (src : Operand)
  | extend (k : MovxKind) (ds ss : Size) (dst : GPR) (src : Operand)
  | lea (sz : Size) (dst : GPR) (src : Ea)
  | alu (k : BinKind) (sz : Size) (dst : GPR) (src : Operand)
  | compare (sz : Size) (left right : Operand)
  | choose (c : Cc) (sz : Size) (dst : GPR) (src : Operand)
  | select (c : Cc) (dst : GPR)

def Scalar.op : Scalar → X86.Op
  | .landing => .endbr64
  | .mov z d s => .mov z (.reg d) s
  | .extend k out z r s => .movx k out z r s
  | .lea z d s => .lea z d s
  | .alu k z d s => .bin k z (.reg d) s
  | .compare z a b => .bin .cmp z a b
  | .choose c z d s => .cmov c z d s
  | .select c d => .setcc c (.reg d)

def Scalar.dst : Scalar → Option GPR
  | .landing | .compare .. => none
  | .mov _ r _ | .extend _ _ _ r _ | .lea _ r _ | .alu _ _ r _ | .select _ r | .choose _ _ r _ => some r

def Scalar.valid : Scalar → Bool
  | .compare _ a b => wellFormed2 a b
  | _ => true

theorem Scalar.frame (k : Scalar) (s : Cpu) (n : Nat) (legal : k.op.lockIllegal = false)
    (valid : k.valid = true)
    (live : s.stopped = false)
    (r : GPR) (keep : k.dst ≠ some r) :
    let t := X86.step ⟨k.op, n⟩ s
    t.stopped = false ∧ t.rip = s.rip + BitVec.ofNat 64 n ∧
    t.mem = s.mem ∧ t.regs.get r = s.regs.get r := by
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
  cases k with
  | landing => simp [op, Cpu.setRip]; exact live
  | compare z a b =>
    change wellFormed2 a b = true at valid
    simp only [op, valid, Bool.not_true, Bool.false_eq_true, ite_false]
    exact ⟨live, rfl, rfl, rfl⟩
  | alu k z d src =>
    have ne : d ≠ r := fun e => keep (congrArg some e)
    cases k <;> simp [op, wellFormed2, Operand.isMem, Cpu.writeOperand,
      Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.undefBit, ne] <;> exact live
  | mov _ d _ | extend _ _ _ d _ | lea _ d _ | select _ d | choose _ _ d _ =>
    have ne : d ≠ r := fun e => keep (congrArg some e)
    simp [op, wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.setRip,
      Cpu.setReg, ne] <;> exact live

private def disp32 : Bytes → Option Word
  | [a,b,c,d] => some ((d ++ c ++ b ++ a).signExtend 64)
  | _ => none

private def gpr (n : Nat) : GPR := GPR.ofIndex (Fin.ofNat 16 n)

/-- No SIB or address-size prefix in this subset. The encoding for a
RIP-relative operand depends on the low three bits even with REX.B. -/
private def operand (rex m : Nat) (tail : Bytes) : Option Operand := do
  let rm := m % 8
  let r := gpr (rm + 8 * (rex % 2))
  if m / 64 == 3 then
    guard tail.isEmpty
    return .reg r
  guard (rm != 4)
  if m / 64 == 0 && rm == 5 then
    return .mem { ripRel := true, disp := ← disp32 tail }
  let d ← match m / 64, tail with
    | 0, [] => some (0 : Word)
    | 1, [b] => some (b.signExtend 64)
    | 2, bs => disp32 bs
    | _, _ => none
  return .mem { base := some r, disp := d }

private def binary (n : Nat) : Option BinKind :=
  [BinKind.add, .or, .adc, .sbb, .and, .sub, .xor, .cmp][n]?

private def scalar (bs : Bytes) : Option Scalar := do
  if bs == [0xf3, 0x0f, 0x1e, 0xfa] then return .landing
  let (rex, bytes) := match bs with
    | b :: rest => if b.toNat / 16 == 4 then (b.toNat, rest) else (0, bs)
    | [] => (0, [])
  let b :: rest := bytes | none
  let o := b.toNat
  let z := X64.width (rex.testBit 3)
  if o / 8 == 23 && z == .q then
    let [a,b,c,d,e,f,g,h] := rest | none
    return .mov z (gpr (o%8 + 8*(rex%2))) (.imm (h ++ g ++ f ++ e ++ d ++ c ++ b ++ a))
  if o / 8 == 23 && z == .d then
    return .mov z (gpr (o%8 + 8*(rex%2))) (.imm (← disp32 rest))
  if o / 8 == 22 then
    let [v] := rest | none
    guard (rex != 0 || o%8 < 4)
    return .mov .b (gpr (o%8 + 8*(rex%2))) (.imm (v.zeroExtend 64))
  let (op, args) ← if o == 15 then do
      let ext :: tail := rest | none
      pure (256 + ext.toNat, tail)
    else pure (o, rest)
  let modrm :: tail := args | none
  let m := modrm.toNat
  let field := m / 8 % 8
  let r := gpr (field + 8*(rex/4%2))
  let rm := gpr (m%8 + 8*(rex%2))
  if op == 0xc7 || op == 0x81 || op == 0x83 then
    guard (m ≥ 192)
    let v ← if op == 0x83 then do
        let [v] := tail | none
        pure (v.signExtend 64)
      else disp32 tail
    if op == 0xc7 then
      guard (field == 0)
      return .mov z rm (.imm v)
    return .alu (← binary field) z rm (.imm v)
  let src ← operand rex m tail
  if op == 0x39 then return .compare z src (.reg r)
  if op/16 == 0x14 then return .choose (← condition (op%16)) z r src
  if op == 0x8b then return .mov z r src
  if op == 0x8d then
    let .mem ea := src | none
    return .lea z r ea
  if op == 0x63 && z == .q then return .extend .sign z .d r src
  if op == 0x1b6 || op == 0x1b7 || op == 0x1be || op == 0x1bf then
    let byte := op%2 == 0
    guard (!byte || m < 192 || rex != 0 || m%8 < 4)
    return .extend (if op < 0x1be then .zero else .sign) z (if byte then .b else .w) r src
  if op%8 == 3 then return .alu (← binary (op/8)) z r src
  if op == 0x85 then
    return .alu .test z r src
  guard (m ≥ 192)
  if op == 0x89 then return .mov z rm (.reg r)
  if op/16 == 0x19 then
    guard (rex != 0 || m%8 < 4)
    return .select (← condition (op%16)) rm
  guard (op%8 == 1)
  return .alu (← binary (op/8)) z rm (.reg r)

def decode (bs : Bytes) : Option Scalar :=
  (scalar bs).filter fun k => decide (k.dst ≠ some .rsp) && !k.op.lockIllegal && k.valid

/-- The widths describe only the body. Exactly one near return must follow. -/
def checkBody : List Nat → Bytes → Bool
  | [], bs => bs == X64.encode .exit
  | n :: ns, bs => decide (0 < n ∧ n ≤ bs.length) &&
      (decode (bs.take n)).isSome && checkBody ns (bs.drop n)

/-- Conservative destination indices in instruction order, including
the final stack update. A client can project any register allocation. -/
def destinations : List Nat → Bytes → List Nat
  | [], _ => [GPR.rsp.index.val]
  | n :: ns, bs =>
    let reg := (decode (bs.take n)).bind Scalar.dst
    reg.toList.map (fun r => r.index.val) ++ destinations ns (bs.drop n)

structure Range where
  pc : Nat
  size : Nat
  widths : List Nat
  table : Nat
  index : Nat
  writes : List Nat := []

/-- Check a defined STT_FUNC in a standard ELF64 symbol table. Names
and section labels play no role. Extended section indices are excluded. -/
def symbol (read : Nat → Nat → Option Nat) (length : Nat) (a : Range) : Option (Nat × Nat) := do
  let sections ← read 40 8
  let count ← read 60 2
  guard (read 58 2 == some 64 && 0 < a.table && a.table < count &&
    sections + count * 64 ≤ length)
  let header := sections + 64 * a.table
  let kind ← read (header+4) 4
  guard ((kind == 2 || kind == 11) && read (header+56) 8 == some 24)
  let start ← read (header+24) 8
  let size ← read (header+32) 8
  guard (start + size ≤ length && size%24 == 0 && a.index < size/24)
  let sym := start + 24 * a.index
  let info ← read (sym+4) 1
  let shndx ← read (sym+6) 2
  guard (info%16 == 2 && 0 < shndx && shndx < count && shndx < 0xff00)
  return (← read (sym+8) 8, ← read (sym+16) 8)

def accepts (f : File) (l : File.Layout) (a : Range) : Bool :=
  symbol f.field f.size a == some (a.pc, a.size) &&
  l.loads.any fun r => r.executable && decide (r.virtualAddress ≤ a.pc) &&
    decide (a.pc + a.size ≤ r.virtualAddress + r.fileSize) && decide (a.pc + a.size ≤ 2^64) &&
    checkBody a.widths (f.block r a.pc a.size) &&
    destinations a.widths (f.block r a.pc a.size) == a.writes

abbrev target (p : Platform) : Platform :=
  { platform p with ControlState := Option (List Nat) }

variable {p : Platform}
abbrev World (p : Platform) := MachineState (target p)
abbrev cpu (i : CpuId) (s : World p) : Cpu := (s.cpus i).arch.isa
abbrev todo (i : CpuId) (s : World p) : Option (List Nat) := (s.cpus i).control

def issue (i : CpuId) (s : World p) (ins : Instr) (rest : Option (List Nat)) : World p :=
  let c := s.cpus i
  replaceCpu s i { c with arch := retire c.arch (X86.step ins (cpu i s)), control := rest }

@[simp] theorem issued (i : CpuId) (s : World p) (ins : Instr) (rest) :
    cpu i (issue i s ins rest) = X86.step ins (cpu i s) := by
  simp [cpu, issue, replaceCpu, retire]

@[simp] theorem remaining (i : CpuId) (s : World p) (ins : Instr) (rest) :
    todo i (issue i s ins rest) = rest := by simp [todo, issue, replaceCpu]

def port (i : CpuId) (s : World p) (n : Nat) : Bytes :=
  (fetch s.memory (cpu i s).rip.toNat n).map UInt8.toBitVec

def tick (i : CpuId) (s : World p) : Option (World p) := do
  guard (!(cpu i s).stopped)
  match ← todo i s with
  | [] =>
    guard (port i s 1 == X64.encode .exit)
    return issue i s (X64.instr .exit) none
  | n :: ns =>
    let k ← decode (port i s n)
    return issue i s ⟨k.op, n⟩ (some ns)

def machine (p : Platform) (i : CpuId) : MachineSemantics (target p) where
  step s label t := label = .tau ∧ tick i s = some t

def memory (i : CpuId) (s : World p) := (s.memory, (cpu i s).mem)

def saved (s : Cpu) := s.readMem .q (s.regs.get .rsp)

def returns (s t : Cpu) : Prop :=
  t.stopped = false ∧ t.rip = saved s ∧ t.regs.get .rsp = s.regs.get .rsp + 8

/-- A linear effect graph. Body nodes advance the PC and preserve the
stack pointer. The return edge reads the stack. Other register values
and flags are abstracted away. -/
def graph (p : Platform) (i : CpuId) : MachineSemantics (target p) where
  step s l t := l = .tau ∧ memory i t = memory i s ∧
    match todo i s with
    | none => False
    | some [] => todo i t = none ∧ returns (cpu i s) (cpu i t)
    | some (n :: ns) => todo i t = some ns ∧ (cpu i t).stopped = false ∧
        (cpu i t).rip = (cpu i s).rip + BitVec.ofNat 64 n ∧
        (cpu i t).regs.get .rsp = (cpu i s).regs.get .rsp

/-- A total path, including the final return, with a frame for every edge. -/
inductive Path (i : CpuId) : World p → Nat → World p → Prop
  | done {s} : todo i s = none → Path i s 0 s
  | more {s t u n} : tick i s = some t → (graph p i).step s .tau t →
      Path i t n u → Path i s (n+1) u

theorem Path.run {i : CpuId} {s u : World p} {n : Nat} (h : Path i s n u) :
    Steps (machine p i) s (List.replicate n .tau) u ∧ todo i u = none := by
  induction h with
  | done h => exact ⟨.refl _, h⟩
  | more step _ _ ih =>
    rw [List.replicate_succ]
    exact ⟨.step ⟨rfl, step⟩ ih.1, ih.2⟩

def simulation (p : Platform) (i : CpuId) :
    ForwardSim (machine p i) (graph p i) some where
  rel s t := s = t ∧ ∃ n u, Path i s n u
  sim := by
    rintro s l t _ ⟨rfl, n, u, path⟩ ⟨rfl, next⟩
    cases path with
    | done stop => simp [tick, stop, guard] at next
    | more h edge tail =>
      cases Option.some.inj (next.symm.trans h)
      exact ⟨t, .single edge, rfl, _, _, tail⟩

theorem Path.preserves {i : CpuId} {s u : World p} {n : Nat} (h : Path i s n u) :
    ∀ t, Reachable (machine p i) s t → memory i t = memory i s := by
  refine (simulation p i).sound_safety (init₂ := s) (AbsSafe := fun t => memory i t = memory i s)
    (ConcSafe := fun t => memory i t = memory i s) (init₁ := s) ?_ ?_ ?_
  · exact ⟨rfl, n, u, h⟩
  · exact fun _ _ rel safe => rel.1.symm ▸ safe
  · exact Reachable.invariant_induction (Inv := fun t => memory i t = memory i s) rfl fun _ _ _ ih step => step.2.1.trans ih

theorem Path.prefix {i : CpuId} {s u : World p} {n : Nat} (h : Path i s n u)
    {tr t} (steps : Steps (machine p i) s tr t) :
    tr.length ≤ n ∧ (tr.length = n → t = u) := by
  induction h generalizing tr t with
  | done stop =>
    cases steps with
    | refl => exact ⟨Nat.le_refl _, fun _ => rfl⟩
    | step h _ =>
      have eq := h.2
      simp [tick, stop, guard] at eq
  | @more s m u n next _ _ ih =>
    cases steps with
    | refl => exact ⟨Nat.zero_le _, by simp⟩
    | step h rest =>
      have eq := Option.some.inj (next.symm.trans h.2)
      subst m
      obtain ⟨bound, last⟩ := ih rest
      exact ⟨Nat.succ_le_succ bound, fun e => last (Nat.succ.inj e)⟩

private theorem splitFetch (m : PhysicalMemory) (pc n k : Nat) :
    fetch m pc (n+k) = fetch m pc n ++ fetch m (pc+n) k := by
  induction n generalizing pc with
  | zero => simp [fetch]
  | succ n ih => simp [Nat.succ_add, fetch, ih, Nat.add_assoc]

private theorem fetchLength (m : PhysicalMemory) (pc n : Nat) :
    (fetch m pc n).length = n := by
  induction n generalizing pc <;> simp_all [fetch]

theorem progress (i : CpuId) (s : World p) (ns : List Nat) (size : Nat)
    (ctrl : todo i s = some ns) (live : (cpu i s).stopped = false)
    (canon : canonical (saved (cpu i s)))
    (bound : (cpu i s).rip.toNat + size ≤ 2^64)
    (ok : checkBody ns (port i s size) = true) :
    ∃ t, Path i s (ns.length + 1) t ∧ returns (cpu i s) (cpu i t) ∧
      ∀ r : GPR, r.index.val ∉ destinations ns (port i s size) →
        (cpu i t).regs.get r = (cpu i s).regs.get r := by
  induction ns generalizing s size with
  | nil =>
    have bytes := beq_iff_eq.mp ok
    have len := congrArg List.length bytes
    simp only [port, List.length_map, fetchLength, X64.encode, List.length_cons,
      List.length_nil] at len
    subst size
    have ret : returns (cpu i s) (cpu i (issue i s (X64.instr .exit) none)) := by
      unfold saved at canon
      simp [returns, saved, X64.instr, X64.operation, X86.step, live, canon, Cpu.setReg,
        Value.writeView]
      exact live
    refine ⟨issue i s (X64.instr .exit) none, .more ?_ ⟨rfl, ?_, ?_⟩ (.done (remaining ..)), ret, ?_⟩
    · simp [tick, live, ctrl, bytes, guard]
    · unfold saved at canon
      simp [memory, X64.instr, X64.operation, X86.step, live, canon]
      rfl
    · rw [ctrl]
      exact ⟨remaining .., ret⟩
    · intro r outside
      have ne : GPR.rsp ≠ r := by
        rintro rfl
        simp [destinations] at outside
      unfold saved at canon
      simp [X64.instr, X64.operation, X86.step, live, canon, Cpu.setReg, ne]
  | cons n ns ih =>
    simp only [checkBody, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at ok
    obtain ⟨⟨⟨pos, le⟩, k, hk⟩, tail⟩ := ok
    simp only [port, List.length_map, fetchLength] at le
    have splitPort : port i s size = port i s n ++
        (fetch s.memory ((cpu i s).rip.toNat+n) (size-n)).map UInt8.toBitVec := by
      unfold port
      conv => lhs; rw [← Nat.add_sub_of_le le, splitFetch, List.map_append]
    rw [splitPort, List.take_left' (by simp [port, fetchLength])] at hk
    rw [splitPort, List.drop_left' (by simp [port, fetchLength])] at tail
    have rules := hk
    simp only [decode, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at rules
    let t := issue i s ⟨k.op, n⟩ (some ns)
    have frame := k.frame (cpu i s) n rules.2.1.2 rules.2.2 live .rsp rules.2.1.1
    have out : (cpu i t).stopped = false ∧ (cpu i t).rip = (cpu i s).rip + BitVec.ofNat 64 n ∧
        (cpu i t).mem = (cpu i s).mem ∧ (cpu i t).regs.get .rsp = (cpu i s).regs.get .rsp := by
      simpa only [t, issued] using frame
    obtain ⟨alive, pc, mem, sp⟩ := out
    have shorter : 0 < size-n := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, fetch, List.map_nil] at tail
      cases ns <;> simp [checkBody, X64.encode] at tail
      omega
    have addr : (cpu i t).rip.toNat = (cpu i s).rip.toNat + n := by
      rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    have stack : saved (cpu i t) = saved (cpu i s) := by simp [saved, Cpu.readMem, mem, sp]
    obtain ⟨u, path, ret, regs⟩ := ih t (size-n) (remaining ..) alive (stack.symm ▸ canon)
      (by rw [addr]; omega) (by unfold port; rw [addr]; exact tail)
    refine ⟨u, .more (t := t) ?_ ⟨rfl, Prod.ext rfl mem, ?_⟩ path, ?_, ?_⟩
    · simp [tick, ctrl, live, hk, guard, t]
    · rw [ctrl]
      exact ⟨remaining .., alive, pc, sp⟩
    · simpa only [returns, stack, sp] using ret
    · intro r outside
      rw [destinations, splitPort, List.take_left' (by simp [port, fetchLength]),
        List.drop_left' (by simp [port, fetchLength]), hk] at outside
      simp only [Option.bind_some, List.mem_append, not_or] at outside
      have ne : k.dst ≠ some r := by
        intro eq
        exact outside.1 (by simp [eq])
      refine (regs r (by unfold port; rw [addr]; exact outside.2)).trans ?_
      simpa only [t, issued] using
        (k.frame (cpu i s) n rules.2.1.2 rules.2.2 live r ne).2.2.2

def entered (i : CpuId) (a : Range) (s : World p) : Prop :=
  (cpu i s).rip.toNat = a.pc ∧ todo i s = some a.widths ∧
  (cpu i s).stopped = false ∧ canonical (saved (cpu i s))

/-- Witness the entry predicate for every surrounding platform state.
The contract itself quantifies over all live callers with a canonical
return address, without requiring this particular register file. -/
theorem enter (i : CpuId) (a : Range) (small : a.pc < 2^64) (s : World p)
    (m : PhysicalMemory) : ∃ t : World p, t.memory = m ∧ entered i a t := by
  let c := s.cpus i
  let x : Cpu := { cpu i s with regs := default, ms := none, rip := BitVec.ofNat 64 a.pc, mem := .empty }
  let b : CpuState (target p) := { c with arch := { c.arch with isa := x }, control := some a.widths }
  refine ⟨replaceCpu { s with memory := m } i b, rfl, ?_⟩
  simp only [entered, cpu, todo, replaceCpu, ↓reduceIte, b, x, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small]
  refine ⟨trivial, trivial, rfl, ?_⟩
  change canonical (Mem.empty.readSize .q ((default : Regs).get .rsp)) = true
  decide +kernel

def contract (i : CpuId) (a : Range) (s : World p) : Contract (target p) where
  pre := entered i a
  post t := memory i t = memory i s
  rely := Eq
  guarantee t u := memory i u = memory i t
  traceSafe tr := tr.length ≤ a.widths.length + 1

/-- Both the safety property and a complete execution. The return
target and stack increment refer to the entry state. -/
def Closed (f : File) (a : Range) : Prop :=
  symbol (le f.bytes) f.bytes.size a = some (a.pc, a.size) ∧
  ∃ img, le f.bytes 16 2 = some 2 ∧ le f.bytes 18 2 = some 62 ∧
    parse f.bytes false = some img ∧ backed img (BitVec.ofNat 64 a.pc) a.size = true ∧
    (∀ (p : Platform) (i : CpuId) (_ : World p) (before : PhysicalMemory),
      ∃ s : World p, s.memory = load img before ∧ entered i a s) ∧
    (∀ before keep, Sealed img keep (load img before)) ∧
    ∀ (p : Platform) (i : CpuId) (s : World p) (keep : Nat → Bool),
      Sealed img keep s.memory → (∀ j, a.pc ≤ j → j < a.pc+a.size → keep j = true) →
      entered i a s →
      (simulation p i).rel s s ∧ ContractSatisfied (machine p i) s (contract i a s) ∧
      ∃ t, Steps (machine p i) s (List.replicate (a.widths.length+1) .tau) t ∧
        todo i t = none ∧ returns (cpu i s) (cpu i t) ∧
        (∀ r : GPR, r.index.val ∉ a.writes → (cpu i t).regs.get r = (cpu i s).regs.get r) ∧
        ∀ tr u, Steps (machine p i) s tr u → tr.length = a.widths.length+1 → u = t

private theorem nonempty {ns : List Nat} {bs : Bytes} (h : checkBody ns bs = true) :
    0 < bs.length := by
  cases ns with
  | nil => rw [beq_iff_eq.mp h]; decide
  | cons n ns =>
    simp only [checkBody, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.lt_of_lt_of_le h.1.1.1 h.1.1.2

theorem verified {f : File} {l : File.Layout} {a : Range}
    (layout : f.layout = some l) (h : accepts f l a = true) : Closed f a := by
  obtain ⟨typ, arch, parsed, bounds⟩ := File.parsed layout
  obtain ⟨sym, bodyOk⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_, ?_⟩
  · rw [show le f.bytes = f.field by funext i n; exact f.field_eq i n, File.size_bytes]
    exact beq_iff_eq.mp sym
  obtain ⟨r, mem, ok⟩ := List.any_eq_true.mp bodyOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨exec, lo⟩, hi⟩, endPC⟩, body⟩, writes⟩ := ok
  simp only [EDSL.ELF.Segment.executable] at exec
  have pos := nonempty body
  simp only [File.block, List.length_map, List.length_range] at pos
  refine ⟨f.image l, typ, arch, parsed, ?_, fun _ i s before => enter i a (by omega) s (load _ before),
    fun before keep => (load_loaded (parse_check parsed) before).sealed keep, ?_⟩
  · obtain ⟨hf, hl⟩ := bounds r mem
    have cov : (f.segment r).covers a.pc = true := by simp [Segment.covers, File.segment, lo]; omega
    have hit : find (f.image l) a.pc = some (f.segment r) :=
      find_separated (parse_check parsed |> Bool.and_eq_true_iff.mp |>.2)
        (List.mem_map_of_mem mem) cov
    simp [backed, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.pc < 2^64 by omega), hit,
      File.segment, exec, ByteArray.size_extract, File.size_bytes, Nat.min_eq_left hf,
      Nat.ne_of_gt pos, hi]
  · intro p i s keep sealed kept entry
    obtain ⟨pc, ctrl, live, canon⟩ := entry
    have bytes : port i s a.size = f.block r a.pc a.size := by
      unfold port
      rw [pc, File.fetched layout mem lo hi sealed kept]
    obtain ⟨t, path, ret, regs⟩ := progress i s a.widths a.size ctrl live canon (by rwa [pc])
      (by rwa [bytes])
    rw [bytes, beq_iff_eq.mp writes] at regs
    refine ⟨⟨rfl, _, _, path⟩, ⟨⟨pc, ctrl, live, canon⟩, ?_, ?_, ?_⟩, t, path.run.1, path.run.2,
      ret, regs, fun _ _ steps => (path.prefix steps).2⟩
    · rintro u label v ⟨tr, steps⟩ step
      have reached : Reachable (machine p i) s u := ⟨tr, steps⟩
      exact (path.preserves v (reached.step step)).trans (path.preserves u reached).symm
    · exact path.preserves
    · exact fun _ _ steps => (path.prefix steps).1

theorem batch {f : File} {l : File.Layout} {rows : List Range}
    (layout : f.layout = some l) (ok : rows.all (accepts f l) = true) :
    ∀ a ∈ rows, Closed f a :=
  fun _ mem => verified layout (List.all_eq_true.mp ok _ mem)

end Solver.Isa.Jit.Elf.Leaf
