import Solver.Binary.Decode
import Solver.Certificate.LinkedFlow
import Solver.Binary.MemLoop
import Solver.CallGraph.ReadOnly

/-! SIMD instructions that do not write data memory. A conversion can
write a general-purpose register. Alignment checks and MXCSR exceptions
can stop the CPU at the instruction instead of advancing RIP. -/
namespace Solver.Certificate.LinkedVector
open X86

def Frame (dst : Option GPR) (a b : Cpu) (nr : Val) : Prop :=
  b.mem = a.mem ∧ (∀ r, dst ≠ some r → b.regs.get r = a.regs.get r) ∧
    ((b.stopped = false ∧ b.rip = nr) ∨ (b.stopped = true ∧ b.rip = a.rip))

private theorem halt (dst : Option GPR) (a : Cpu) (e : MsErr) (nr : Val) :
    Frame dst a (a.halt e) nr := by
  cases h : a.ms <;> simp [Frame, Cpu.halt, h, Cpu.stopped]

private theorem simd (dst : Option GPR) (a : Cpu) (fl : BitVec 32) (k : Cpu → Cpu)
    (nr : Val) (live : a.stopped = false)
    (ok : ∀ s : Cpu, (k s).mem = s.mem ∧
      (∀ r, dst ≠ some r → (k s).regs.get r = s.regs.get r) ∧
      (k s).stopped = s.stopped ∧ (k s).rip = nr) :
    Frame dst a (a.withSimd fl k) nr := by
  unfold Cpu.withSimd
  split
  · exact halt ..
  split
  · exact halt ..
  obtain ⟨mem, regs, same, rip⟩ := ok { a with mxcsr := a.mxcsr ||| fl }
  exact ⟨mem, regs, .inl ⟨same.trans live, rip⟩⟩

structure Read where
  op : Op
  dst : Option GPR
  frame : ∀ (n : Nat) (a : Cpu), a.stopped = false → op.lockIllegal = false →
    Frame dst a (X86.step ⟨op, n⟩ a) (a.rip + BitVec.ofNat 64 n)

local macro "vector_frame" : tactic => `(tactic| (
  subst_vars
  intro n a live legal
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
  repeat' first
    | exact halt ..
    | apply simd _ _ _ _ _ live
      intro s
      refine ⟨rfl, fun r h => ?_, rfl, rfl⟩
      first | rfl | exact Regs.get_set_ne _ _ _ _ (fun eq => h (congrArg some eq))
    | refine ⟨rfl, fun r h => ?_, .inl ⟨live, rfl⟩⟩
      first | rfl | exact Regs.get_set_ne _ _ _ _ (fun eq => h (congrArg some eq))
    | split))

set_option maxHeartbeats 3000000 in
def classify : Op → Option Read
  | op@(.vmov ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vload ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vmovg true ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vmovg false _ _ d) => some ⟨op, some d, by vector_frame⟩
  | op@(.vmovq ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vmovs ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vmovsld ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vmovgld ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vbin ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vbinm ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vcomis ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vcomism ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vminmax ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vminmaxm ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vcvtss2sd ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vcvtss2sdm ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vcvtsd2ss ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vcvtsd2ssm ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vcvtsi2 ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vcvtsi2m ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vcvtt2si _ _ d _) => some ⟨op, some d, by vector_frame⟩
  | op@(.vcvtt2sim _ _ d _) => some ⟨op, some d, by vector_frame⟩
  | op@(.vcvt2si _ _ d _) => some ⟨op, some d, by vector_frame⟩
  | op@(.vcvt2sim _ _ d _) => some ⟨op, some d, by vector_frame⟩
  | op@(.varith ..) => some ⟨op, none, by vector_frame⟩
  | op@(.varithm ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vparith ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vparithm ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vsqrt ..) => some ⟨op, none, by vector_frame⟩
  | op@(.vsqrtm ..) => some ⟨op, none, by vector_frame⟩
  | _ => none

end Solver.Certificate.LinkedVector

/-! Stack offsets are relative to the entry RSP modulo 2^64. A continuation
records both its slot and the word written there by CALL. The instruction
port fetches bytes at the actual RIP, including after every inner RET. -/
namespace Solver.Certificate.LinkedStack
open Solver.Core Solver.Machine.Image X86

abbrev Slots := List (Val × Val)
abbrev Ctx := Val × Slots
abbrev Key := Nat × Ctx
abbrev Graph := List (Key × List UInt8)

def initial : Ctx := (0, [])

inductive VectorStore where
  | scalar (z : Size)
  | integer (z : Size)
  | packed (k : VMovKind)

def VectorStore.op (disp : Val) (x : XmmReg) : VectorStore → Op
  | .scalar z => .vmovsst z {base := some .rsp, disp} x
  | .integer z => .vmovgst z {base := some .rsp, disp} x
  | .packed k => .vstore k {base := some .rsp, disp} x

inductive Action where
  | simple (d : GPR) (i : LinkedFlow.Scalar)
  | vector (v : LinkedVector.Read)
  | spillXmm (kind : VectorStore) (disp : Val) (src : XmmReg)
  | adjust (sub : Bool) (amount : Val)
  | store (z : Size) (disp : Val) (src : Operand)
  | push (src : Operand)
  | pop (d : GPR)
  | call (k : Val)
  | jump (k : Val)
  | branch (c : Cc) (k : Val)
  | ret
  | syscall

def Action.op : Action → Op
  | .simple d i => i.op d
  | .vector v => v.op
  | .spillXmm k disp x => k.op disp x
  | .adjust sub v => .bin (if sub then .sub else .add) .q (.reg .rsp) (.imm v)
  | .store z k x => .mov z (.mem {base := some .rsp, disp := k}) x
  | .push x => .push .q x
  | .pop d => .pop .q (.reg d)
  | .call k => .call (.rel k)
  | .jump k => .jmp (.rel k)
  | .branch c k => .jcc c k
  | .ret => .ret
  | .syscall => .nop none -- never issued, the cut is before system entry

def classify (op : Op) : Option Action := do
  match op with
  | .bin .sub .q (.reg .rsp false) (.imm v) => return .adjust true v
  | .bin .add .q (.reg .rsp false) (.imm v) => return .adjust false v
  | .mov z (.mem ea) x => return .store z ea.disp x
  | .vmovsst z ea x => return .spillXmm (.scalar z) ea.disp x
  | .vmovgst z ea x => return .spillXmm (.integer z) ea.disp x
  | .vstore k ea x => return .spillXmm (.packed k) ea.disp x
  | _ =>
    let some action := LinkedFlow.classify op | return .vector (← LinkedVector.classify op)
    match action with
    | .plain d i => return .simple d i
    | .branch c k => return .branch c k
    | .jump k => return .jump k
    | .call k => return .call k
    | .push x => return .push x
    | .pop d => return .pop d
    | .leave | .countZero .. | .countLoop .. => none
    | .ret => return .ret

def decode (bs : List UInt8) : Option Action := do
  if bs == [0x0f, 0x05] then return .syscall
  let some (.user u) := Solver.Binary.decode bs | none
  let i ← classify u.op
  guard (decide (i.op = u.op))
  return i

def below (peak : Nat) (off : Val) : Bool :=
  decide (0 < (-off).toNat ∧ (-off).toNat ≤ peak)

def writable (peak : Nat) (slots : Slots) (z : Size) (off : Val) : Bool :=
  (Mem.span z off).all fun x =>
    below peak x && slots.all fun s => decide (x ∉ Mem.span .q s.1)

def intact (base : Val) (m : Mem) (slots : Slots) : Prop :=
  ∀ s ∈ slots, m.readSize .q (base + s.1) = s.2

def preserves (base : Val) (peak : Nat) (m m' : Mem) : Prop :=
  ∀ x, below peak x = false → m'.read (base + x) = m.read (base + x)

/-- The caller's eight bytes lie outside the window even if the word
straddles address zero. The bound is on the relative offset only. -/
theorem callerWord {base : Val} {peak : Nat} {m m' : Mem}
    (small : peak < 2^63) (keep : preserves base peak m m') :
    m'.readSize .q base = m.readSize .q base := by
  apply Mem.readN_congr
  intro i hi
  apply keep
  change i < 8 at hi
  simp only [below, decide_eq_false_iff_not, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

theorem spill {z : Size} {off : Val} {peak : Nat} {slots : Slots} {base : Val}
    {m : Mem} (v : Val) (ok : writable peak slots z off = true) (h : intact base m slots) :
    let m' := m.writeSize z (base + off) v
    preserves base peak m m' ∧ intact base m' slots := by
  have misses (x : Val) (outside : x ∉ Mem.span z off) :
      (m.writeSize z (base + off) v).read (base + x) = m.read (base + x) := by
    let p : Solver.Binary.Transfer.Plan := ⟨.fill, z, false, base + off, 0, v⟩
    apply Solver.Binary.Transfer.frame 1 p m
    simp only [Solver.Binary.Transfer.writes, List.append_nil, p, Mem.span]
    intro hit
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp hit
    rw [BitVec.add_assoc] at eq
    exact outside (List.mem_map.mpr ⟨j, hj, (BitVec.add_right_inj _).mp eq⟩)
  constructor
  · intro x hx
    apply misses
    intro hit
    exact Bool.noConfusion (hx.symm.trans (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok x hit)).1)
  · intro s hs
    rw [← h s hs]
    apply Mem.readN_congr
    intro j hj
    rw [BitVec.add_assoc]
    apply misses
    intro hit
    have safe := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hit)).2
    exact of_decide_eq_true (List.all_eq_true.mp safe s hs)
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-- The ISA writes a packed lane as two quadwords, low half first.
Check both spans against every live continuation or register save. -/
def VectorStore.safe (peak : Nat) (slots : Slots) (off : Val) : VectorStore → Bool
  | .scalar z | .integer z => writable peak slots z off
  | .packed _ => writable peak slots .q off && writable peak slots .q (off + 8)

theorem vectorSpill (k : VectorStore) (disp : Val) (x : XmmReg) (a : Cpu) (n : Nat)
    {base sp : Val} (live : a.stopped = false) (rsp : a.regs.get .rsp = base + sp)
    (legal : (k.op disp x).lockIllegal = false) :
    let b := X86.step ⟨k.op disp x, n⟩ a
    b.regs = a.regs ∧
      ((b.stopped = false ∧ b.rip = a.rip + BitVec.ofNat 64 n) ∨
        (b.stopped = true ∧ b.rip = a.rip)) ∧
      ∀ peak slots, k.safe peak slots (sp + disp) = true → intact base a.mem slots →
        preserves base peak a.mem b.mem ∧ intact base b.mem slots := by
  have addr : Ea.addr {base := some .rsp, disp} a (a.rip + BitVec.ofNat 64 n) =
      base + (sp + disp) := by
    change a.regs.get .rsp + 0#64 + disp = _
    rw [BitVec.add_zero, rsp, BitVec.add_assoc]
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
  cases k <;> simp only [VectorStore.op, addr]
  case scalar | integer =>
    exact ⟨rfl, .inl ⟨live, rfl⟩, fun _ _ ok keep => spill ((a.getXmm x).setWidth 64) ok keep⟩
  case packed k =>
    have halt (e : MsErr) : (a.halt e).regs = a.regs ∧
        (a.halt e).stopped = true ∧ (a.halt e).rip = a.rip ∧ (a.halt e).mem = a.mem := by
      cases h : a.ms <;> simp [Cpu.halt, Cpu.stopped, h]
    split
    · obtain ⟨regs, stop, pc, mem⟩ := halt (.byDesign _)
      rw [mem]
      exact ⟨regs, .inr ⟨stop, pc⟩, fun _ _ _ keep => ⟨fun _ _ => rfl, keep⟩⟩
    split
    · obtain ⟨regs, stop, pc, mem⟩ := halt (.illegalOperands _)
      rw [mem]
      exact ⟨regs, .inr ⟨stop, pc⟩, fun _ _ _ keep => ⟨fun _ _ => rfl, keep⟩⟩
    refine ⟨rfl, .inl ⟨live, rfl⟩, ?_⟩
    intro peak slots ok keep
    obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp ok
    have first := spill ((a.getXmm x).setWidth 64) lo keep
    have second := spill (((a.getXmm x) >>> 64).setWidth 64) hi first.2
    simp only [Cpu.writeMem128, Cpu.setRip, Cpu.writeMem, BitVec.add_assoc] at *
    exact ⟨fun q h => (second.1 q h).trans (first.1 q h), second.2⟩

def update (c : Ctx) (nr : Val) : Action → Option Ctx
  | .adjust sub v => some (if sub then c.1 - v else c.1 + v, c.2)
  | .push _ => some (c.1 - 8, c.2)
  | .pop _ => some (c.1 + 8, c.2)
  | .call _ => some (c.1 - 8, (c.1 - 8, nr) :: c.2)
  | .ret => if c.2.isEmpty then none else some (c.1 + 8, c.2.tail)
  | _ => some c

def targets (c : Ctx) (nr : Val) (i : Action) : List Key :=
  match update c nr i with
  | none => []
  | some d =>
    match i with
    | .call k | .jump k => [((nr + k).toNat, d)]
    | .branch _ k => [((nr + k).toNat, d), (nr.toNat, d)]
    | .ret => c.2.head?.toList.map fun s => (s.2.toNat, d)
    | .syscall => []
    | _ => [(nr.toNat, d)]

def allowed (peak : Nat) (trap : Bool) (c : Ctx) (nr : Val) : Action → Bool
  | .simple d i => i.valid && decide (d ≠ .rsp)
  | .spillXmm k disp _ => k.safe peak c.2 (c.1 + disp)
  | .vector v => decide (v.dst ≠ some .rsp)
  | .adjust .. => true
  | .store z k x => !x.isMem && writable peak c.2 z (c.1 + k)
  | .push _ => writable peak c.2 .q (c.1 - 8)
  | .pop d => decide (d ≠ .rsp)
  | .call k => canonical (nr + k) && canonical nr && writable peak c.2 .q (c.1 - 8)
  | .jump k | .branch _ k => canonical (nr + k)
  | .ret => match c.2 with
    | [] => c.1 == 0
    | (off, v) :: _ => c.1 == off && canonical v
  | .syscall => trap

def linked (g : Graph) (c : Ctx) (nr : Val) (i : Action) : Bool :=
  (targets c nr i).all fun key => (g.lookup key).isSome

/-- A balanced index for kernel replay. Search sorts the proposal by PC.
Even an unsorted proposal can only cause a miss. Equal PCs may occur
on both sides of a split with different active continuations. -/
inductive Index where
  | leaf (rows : Graph)
  | fork (pc : Nat) (left right : Index)

def Index.build : Nat → Graph → Index
  | 0, g => .leaf g
  | n+1, g =>
    let mid := g.length / 2
    if mid == 0 then .leaf g else
    .fork (g[mid]?.map (·.1.1) |>.getD 0) (build n (g.take mid)) (build n (g.drop mid))

def Index.has (key : Key) : Index → Bool
  | .leaf g => (g.lookup key).isSome
  | .fork pc a b =>
    (key.1 ≤ pc && a.has key) || (pc ≤ key.1 && b.has key)

theorem Index.hit (key : Key) (n : Nat) (g : Graph)
    (ok : (build n g).has key = true) : (g.lookup key).isSome = true := by
  induction n generalizing g with
  | zero => exact ok
  | succ n ih =>
    rw [build] at ok
    split at ok
    · exact ok
    simp only [has, Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with h | h
    · have found := ih _ h.2
      simp at found ⊢
      obtain ⟨bs, mem⟩ := found
      exact ⟨bs, List.mem_of_mem_take mem⟩
    · have found := ih _ h.2
      simp at found ⊢
      obtain ⟨bs, mem⟩ := found
      exact ⟨bs, List.mem_of_mem_drop mem⟩

def indexed (g : Graph) (c : Ctx) (nr : Val) (i : Action) : Bool :=
  let table := Index.build (g.length.log2 + 1) g
  (targets c nr i).all fun key => table.has key

theorem indexed_sound {g : Graph} {c : Ctx} {nr : Val} {i : Action}
    (ok : indexed g c nr i = true) : linked g c nr i = true :=
  List.all_eq_true.mpr fun k h => Index.hit k _ g (List.all_eq_true.mp ok k h)

def Action.simd : Action → Bool
  | .vector _ | .spillXmm .. => true
  | _ => false

def Action.cut : Action → Bool
  | .syscall => true
  | _ => false

def checkRow (g : Graph) (peak : Nat) (trap : Bool) (key : Key) (bs : List UInt8) : Bool :=
  let nr := BitVec.ofNat 64 key.1 + BitVec.ofNat 64 bs.length
  decide (key.1 + bs.length ≤ 2^64) && (decode bs).any fun i =>
    (i.cut == (bs == [0x0f, 0x05])) && !i.op.lockIllegal && allowed peak trap key.2 nr i && indexed g key.2 nr i

def check (g : Graph) (peak : Nat) (trap : Bool) (entry : Nat) : Bool :=
  (g.lookup (entry, initial)).isSome && decide (peak < 2^63) &&
    g.all fun (k, bs) => checkRow g peak trap k bs

def ready (g : Graph) (base : Val) (a : Cpu) : Option Ctx → Prop
  | none => True
  | some c => a.stopped = false ∧ (g.lookup (a.rip.toNat, c)).isSome = true ∧
      a.regs.get .rsp = base + c.1 ∧ intact base a.mem c.2

private theorem pushed {g : Graph} {peak : Nat} {base nr : Val} {a : Cpu} {c : Ctx}
    (v : Val) (live : a.stopped = false) (sp : a.regs.get .rsp = base + c.1)
    (keep : intact base a.mem c.2) (ok : writable peak c.2 .q (c.1 - 8) = true)
    (dest : (g.lookup (nr.toNat, c.1 - 8, c.2)).isSome = true) :
    let b := (a.push .q v).setRip nr
    preserves base peak a.mem b.mem ∧ ready g base b (some (c.1 - 8, c.2)) := by
  have safe := spill v ok keep
  have eq : a.regs.get .rsp - 8 = base + (c.1 - 8) := by
    rw [sp, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
  refine ⟨?_, live, dest, ?_, ?_⟩ <;>
    simp only [Cpu.push, Size.bytes, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Value.writeView_q,
      Regs.get_set_same, Bool.false_eq_true, ite_false, show BitVec.ofNat 64 8 = 8 from rfl, eq] <;>
    first | exact safe.1 | exact safe.2

set_option maxHeartbeats 1500000 in
theorem advanceFrom {g : Graph} {peak : Nat} {base : Val} {trap : Bool} {c : Ctx}
    (a : Cpu) (i : Action) (n : Nat) (live : a.stopped = false)
    (sp : a.regs.get .rsp = base + c.1) (keep : intact base a.mem c.2)
    (run : i ≠ .syscall) (legal : i.op.lockIllegal = false)
    (ok : allowed peak trap c (a.rip + BitVec.ofNat 64 n) i = true)
    (edges : linked g c (a.rip + BitVec.ofNat 64 n) i = true) :
    let b := X86.step ⟨i.op, n⟩ a
    preserves base peak a.mem b.mem ∧
      (ready g base b (update c (a.rip + BitVec.ofNat 64 n) i) ∨
        (i.simd = true ∧ b.stopped = true ∧ b.rip = a.rip)) := by
  have refl : preserves base peak a.mem a.mem := fun _ _ => rfl
  cases i <;> simp only [Action.simd, Bool.false_eq_true, false_and, or_false, true_and]
  case syscall => contradiction
  case spillXmm k disp x =>
    obtain ⟨regs, next, writes⟩ := vectorSpill k disp x a n live sp legal
    obtain ⟨safe, slots⟩ := writes peak c.2 ok keep
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [Action.op, update]
    refine ⟨safe, ?_⟩
    rcases next with ⟨alive, rip⟩ | stopped
    · exact .inl ⟨alive, rip.symm ▸ edges, by rw [regs, sp], slots⟩
    · exact .inr stopped
  case vector v =>
    obtain ⟨mem, reg, next⟩ := v.frame n a live legal
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [Action.op, update, mem]
    refine ⟨refl, ?_⟩
    rcases next with ⟨alive, rip⟩ | stopped
    · exact .inl ⟨alive, rip.symm ▸ edges, (reg .rsp (of_decide_eq_true ok)).trans sp, mem.symm ▸ keep⟩
    · exact .inr stopped
  case simple d i =>
    obtain ⟨valid, ne⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨mem, rip, alive, rsp⟩ := LinkedFlow.scalar_frame d i n a live legal valid
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [Action.op, update, ready, mem, rip, rsp (of_decide_eq_true ne)]
    exact ⟨refl, alive, edges, sp, keep⟩
  case adjust sub v =>
    cases sub <;>
      simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges <;>
      simp only [Action.op, Bool.false_eq_true, ↓reduceIte, X86.step, live, update] <;>
      refine ⟨refl, live, edges, ?_, keep⟩ <;>
      simp [Cpu.setRip, Cpu.writeOperand, Cpu.setReg, Cpu.readOperand, Cpu.getReg,
        wellFormed2, Operand.isMem, Flags.addResult, Flags.subResult, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  case store z k x =>
    obtain ⟨src, permit⟩ := Bool.and_eq_true_iff.mp ok
    have form : wellFormed2 (.mem {base := some .rsp, disp := k}) x = true := src
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [Action.op] at legal
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false, Action.op, form,
      Bool.not_true, Cpu.writeOperand, update]
    have ea : Ea.addr {base := some .rsp, disp := k} a (a.rip + BitVec.ofNat 64 n) =
        base + (c.1 + k) := by
      change a.regs.get .rsp + 0#64 + k = _
      rw [BitVec.add_zero, sp, BitVec.add_assoc]
    rw [ea]
    have safe := spill (a.readOperand z (a.rip + BitVec.ofNat 64 n) x) permit keep
    exact ⟨safe.1, live, edges, sp, safe.2⟩
  case push x =>
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [Action.op] at legal
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false, Action.op, update]
    exact pushed _ live sp keep ok edges
  case pop d =>
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [Action.op, X86.step, live, Bool.false_eq_true, ite_false, update]
    refine ⟨refl, live, edges, ?_, keep⟩
    have ne : d ≠ .rsp := of_decide_eq_true ok
    simp [Cpu.popValue, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Regs.get_set_ne _ _ _ _ ne, sp, Size.bytes, BitVec.add_assoc]
  case branch cond k =>
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at edges
    simp only [allowed] at ok
    simp only [X86.step, legal, live, Bool.false_eq_true, ite_false]
    simp only [Action.op,
      Cpu.setRipChecked, ok, ↓reduceIte, update]
    split
    · exact ⟨refl, live, edges.1, sp, keep⟩
    · exact ⟨refl, live, edges.2, sp, keep⟩
  case jump k =>
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [allowed] at ok
    simp only [Action.op, X86.step, live, Cpu.setRipChecked, ok, ↓reduceIte, update]
    exact ⟨refl, live, edges, sp, keep⟩
  case call k =>
    simp only [allowed, Bool.and_eq_true] at ok
    simp only [linked, targets, update, List.all_cons, List.all_nil, Bool.and_true] at edges
    simp only [Action.op] at legal
    simp only [Action.op, X86.step, legal, live, ok.1.1, ↓reduceIte, update]
    have safe := spill (a.rip + BitVec.ofNat 64 n) ok.2 keep
    have eq : a.regs.get .rsp - 8 = base + (c.1 - 8) := by
      rw [sp, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    refine ⟨?_, live, edges, ?_, ?_⟩ <;>
      simp only [Cpu.push, Size.bytes, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Value.writeView_q,
        Regs.get_set_same, Bool.false_eq_true, ite_false, show BitVec.ofNat 64 8 = 8 from rfl, eq]
    · exact safe.1
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact Solver.Machine.Arch.X86.readBack _ _ _
      · exact safe.2 _ h
  case ret =>
    cases slots : c.2 with
    | nil =>
      simp [slots, update, ready, Action.op, X86.step, live, Cpu.setReg, Cpu.halt]
      split <;> first | exact refl | split <;> exact refl
    | cons s tail =>
      obtain ⟨off, v⟩ := s
      simp only [allowed, slots, Bool.and_eq_true, beq_iff_eq] at ok
      simp [linked, targets, update, slots] at edges
      rw [slots] at keep
      have read : a.readMem .q (a.regs.get .rsp) = v := by
        rw [sp, ok.1]
        exact keep (off, v) (by simp)
      simp only [Action.op] at legal
      simp only [Action.op, X86.step, legal, live, read, ok.2, ↓reduceIte, update, slots,
        List.isEmpty_cons, Bool.false_eq_true, List.tail_cons]
      refine ⟨refl, live, by simpa using edges, ?_, fun s hs => keep s (List.mem_cons_of_mem _ hs)⟩
      simp [Cpu.setReg, sp, BitVec.add_assoc]

theorem advance {g : Graph} {peak : Nat} {base : Val} {trap : Bool} {c : Ctx}
    (a : Cpu) (i : Action) (n : Nat) (h : ready g base a (some c))
    (run : i ≠ .syscall) (legal : i.op.lockIllegal = false)
    (ok : allowed peak trap c (a.rip + BitVec.ofNat 64 n) i = true)
    (edges : linked g c (a.rip + BitVec.ofNat 64 n) i = true) :
    let b := X86.step ⟨i.op, n⟩ a
    preserves base peak a.mem b.mem ∧
      (ready g base b (update c (a.rip + BitVec.ofNat 64 n) i) ∨
        (i.simd = true ∧ b.stopped = true ∧ b.rip = a.rip)) :=
  advanceFrom a i n h.1 h.2.2.1 h.2.2.2 run legal ok edges

def platform : Platform := { LinkedLeaf.platform with ControlState := Option Ctx }
abbrev State := MachineState platform
def cpu (s : State) : Cpu := (s.cpus 0).arch
def context (s : State) : Option Ctx := (s.cpus 0).control

def retire (s : State) (b : Cpu) (d : Option Ctx) : State :=
  { s with cpus := fun j => if j = 0 then { s.cpus 0 with arch := b, control := d }
                           else s.cpus j }

def issue (g : Graph) (s : State) : Option State := do
  let c ← context s
  let a := cpu s
  guard (!a.stopped)
  let bs ← g.lookup (a.rip.toNat, c)
  let bytes := fetch s.memory a.rip.toNat bs.length
  if bytes == [0x0f, 0x05] then none else
    let i ← decode bytes
    return retire s (X86.step ⟨i.op, bs.length⟩ a) (update c (a.rip + BitVec.ofNat 64 bs.length) i)

def machine (g : Graph) : MachineSemantics platform :=
  ⟨fun s l t => l = .tau ∧ issue g s = some t⟩

def code (g : Graph) : LinkedFlow.Code := g.map fun ((pc, _), bs) => ((pc, false), bs)

/-- A SIMD stop retains the current PC and live return context. It is
neither an outer return nor a syscall cut. -/
def vectorStop (g : Graph) (s : State) : Prop :=
  (cpu s).stopped = true ∧ ∃ c bs i, context s = some c ∧
    g.lookup ((cpu s).rip.toNat, c) = some bs ∧ decode bs = some i ∧ i.simd = true

theorem vectorStop.no_issue {g : Graph} {s : State} (stop : vectorStop g s) :
    issue g s = none := by
  cases ctx : context s <;> simp [issue, ctx, stop.1, guard]

def invariant (g : Graph) (base : Val) (s : State) : Prop :=
  LinkedFlow.Bound (code g) s.memory ∧ (ready g base (cpu s) (context s) ∨ vectorStop g s)

def finished (g : Graph) (trap : Bool) (s : State) : Prop :=
  context s = none ∨ (trap = true ∧ fetch s.memory (cpu s).rip.toNat 2 = [0x0f, 0x05]) ∨ vectorStop g s

/-- A canonical caller word resumes execution. A noncanonical word
stops the model before the stack pop commits. -/
def returned (base target : Val) (b : Cpu) : Prop :=
  if canonical target then
    b.stopped = false ∧ b.rip = target ∧ b.regs.get .rsp = base + 8
  else
    b.stopped = true ∧ b.regs.get .rsp = base

theorem outerReturn {peak : Nat} {trap : Bool} {base : Val} {c : Ctx}
    (a : Cpu) (i : Action) (n : Nat) (live : a.stopped = false)
    (sp : a.regs.get .rsp = base + c.1)
    (ok : allowed peak trap c (a.rip + BitVec.ofNat 64 n) i = true)
    (done : update c (a.rip + BitVec.ofNat 64 n) i = none) :
    returned base (a.readMem .q base) (X86.step ⟨i.op, n⟩ a) := by
  cases i <;> simp [update] at done
  simp [allowed, done] at ok
  rw [ok, BitVec.add_zero] at sp
  simp only [Action.op, X86.step, live, Bool.false_eq_true, ↓reduceIte, sp, returned]
  split
  · exact ⟨live, rfl, by simp [Cpu.setReg]⟩
  · have running : a.ms = none := by simpa [Cpu.stopped] using live
    simp [Cpu.halt, running, Cpu.stopped, sp]

def guarantee (base : Val) (peak : Nat) (s t : State) : Prop :=
  s.memory = t.memory ∧ preserves base peak (cpu s).mem (cpu t).mem ∧
    (context t = none → returned base ((cpu s).readMem .q base) (cpu t))

theorem progress {g : Graph} {peak entry : Nat} {trap : Bool} {base : Val} {s : State}
    (ok : check g peak trap entry = true) (inv : invariant g base s) :
    (finished g trap s ∧ issue g s = none) ∨
    ∃ t, issue g s = some t ∧ guarantee base peak s t ∧ invariant g base t := by
  obtain ⟨bound, live⟩ := inv
  rcases live with live | stop
  case inr => exact .inl ⟨.inr (.inr stop), stop.no_issue⟩
  cases ctx : context s with
  | none => exact .inl ⟨.inl ctx, by simp [issue, ctx]⟩
  | some c =>
    rw [ctx] at live
    obtain ⟨bs, found⟩ := Option.isSome_iff_exists.mp live.2.1
    have row : (((cpu s).rip.toNat, c), bs) ∈ g := by
      obtain ⟨xs, ys, rfl, _⟩ := List.lookup_eq_some_iff.mp found
      simp
    have bytes : fetch s.memory (cpu s).rip.toNat bs.length = bs :=
      bound _ (List.mem_map.mpr ⟨_, row, rfl⟩)
    have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ row
    simp only [checkRow, Bool.and_eq_true, BitVec.ofNat_toNat, BitVec.setWidth_eq] at checked
    obtain ⟨i, dec, good⟩ := (Option.any_eq_true _ _).mp checked.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at good
    obtain ⟨⟨⟨kind, legal⟩, permit⟩, edges⟩ := good
    by_cases cut : bs = [0x0f, 0x05]
    · subst bs
      have eq : i = .syscall := Option.some.inj (dec.symm.trans (by rfl))
      subst i
      change fetch s.memory (cpu s).rip.toNat 2 = [0x0f, 0x05] at bytes
      exact .inl ⟨.inr (.inl ⟨permit, bytes⟩), by simp [issue, ctx, live.1, guard, found, bytes]⟩
    have run : i ≠ .syscall := by
      intro eq
      subst i
      simp [Action.cut, cut] at kind
    obtain ⟨same, after⟩ := advance (cpu s) i bs.length live run
      legal permit (indexed_sound edges)
    let t := retire s (X86.step ⟨i.op, bs.length⟩ (cpu s))
      (update c ((cpu s).rip + BitVec.ofNat 64 bs.length) i)
    refine .inr ⟨t, ?_, ⟨rfl, ?_, ?_⟩, bound, ?_⟩
    · simp [issue, ctx, live.1, guard, found, bytes, cut, dec, t]
    · simpa [t, retire, cpu] using same
    · exact outerReturn (cpu s) i bs.length live.1 live.2.2.1 permit
    · rcases after with next | ⟨vec, stop, rip⟩
      · left; simpa [t, retire, cpu, context] using next
      · right
        have sameCtx : ∀ nr, update c nr i = some c := by
          cases i <;> simp [Action.simd, update] at vec ⊢
        have result : cpu t = X86.step ⟨i.op, bs.length⟩ (cpu s) := by simp [t, retire, cpu]
        refine ⟨by rw [result, stop], c, bs, i, ?_, ?_, dec, vec⟩
        · simp [t, retire, context, sameCtx]
        · rw [result, rip, found]

def summary (g : Graph) (peak : Nat) (trap : Bool) : Solver.CallGraph.Summary platform Nat where
  rely _ _ := True
  contract entry init :=
    let base := (cpu init).regs.get .rsp
    { pre := fun s => invariant g base s ∧ context s = some initial ∧ (cpu s).rip.toNat = entry
      post := fun s => invariant g base s ∧ s.memory = init.memory ∧
        preserves base peak (cpu init).mem (cpu s).mem ∧
        (finished g trap s ∨ ∃ t, issue g s = some t) ∧
        (context s = none → returned base ((cpu init).readMem .q base) (cpu s))
      rely := fun _ _ => True
      guarantee := guarantee base peak
      traceSafe := fun _ => True }

theorem sound {g : Graph} {peak entry : Nat} {trap : Bool}
    (ok : check g peak trap entry = true) : (summary g peak trap).Valid (machine g) := by
  intro x init pre _
  let base := (cpu init).regs.get .rsp
  have one : ∀ s l t, invariant g base s → (machine g).step s l t →
      guarantee base peak s t ∧ invariant g base t := by
    rintro s l t inv ⟨_, step⟩
    rcases progress ok inv with ⟨_, stop⟩ | ⟨u, edge, safe⟩
    · simp [stop] at step
    · cases Option.some.inj (edge.symm.trans step)
      exact safe
  have ind := Reachable.invariant_induction (M := machine g) (init := init)
    (Inv := fun s => invariant g base s ∧ s.memory = init.memory ∧
      preserves base peak (cpu init).mem (cpu s).mem ∧
      (context s = none → returned base ((cpu init).readMem .q base) (cpu s)))
    ⟨pre.1, rfl, fun _ _ => rfl, by simp [pre.2.1]⟩ (by
      rintro s l t ⟨inv, text, data, _⟩ edge
      obtain ⟨⟨codeEq, mem, exit⟩, next⟩ := one s l t inv edge
      refine ⟨next, codeEq.symm.trans text, fun q h => (mem q h).trans (data q h), ?_⟩
      have small : peak < 2^63 :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
      simp only [Cpu.readMem, callerWord small data] at exit
      exact exit)
  refine ⟨pre, fun s l t path edge => (one s l t (ind s path).1 edge).1,
    ?_, fun _ _ _ => trivial⟩
  intro s path
  obtain ⟨inv, text, data, exit⟩ := ind s path
  refine ⟨inv, text, data, ?_, exit⟩
  rcases progress ok inv with ⟨done, _⟩ | ⟨t, edge, _⟩
  · exact .inl done
  · exact .inr ⟨t, edge⟩

open Solver.Machine.Relocation

def Verified (addr bias : Nat) (g : Graph) (peak : Nat) (trap : Bool) : Prop :=
  (∀ s : State, context s = some initial → (cpu s).stopped = false →
    (cpu s).rip.toNat = addr + bias → LinkedFlow.Bound (code g) s.memory →
    ContractSatisfied (machine g) s ((summary g peak trap).contract (addr + bias) s)) ∧
  ∀ file l, LinkedImage.layout file bias = some l →
    LinkedImage.valid l (fun _ => 0) = true → LinkedFlow.Projects l (code g) →
    ∀ (values : Nat → BitVec 64) (s : State), context s = some initial →
      (cpu s).stopped = false → (cpu s).rip.toNat = addr + bias →
      let t := { s with memory := load (patch l.img (l.fixes values)) s.memory }
      ContractSatisfied (machine g) t ((summary g peak trap).contract (addr + bias) t)

theorem verified {addr bias peak : Nat} {g : Graph} {trap : Bool}
    (ok : check g peak trap (addr + bias) = true) : Verified addr bias g peak trap := by
  have run : ∀ s : State, context s = some initial → (cpu s).stopped = false →
      (cpu s).rip.toNat = addr + bias → LinkedFlow.Bound (code g) s.memory →
      ContractSatisfied (machine g) s ((summary g peak trap).contract (addr + bias) s) := by
    intro s start live rip bytes
    apply sound ok (addr + bias) s _ trivial
    refine ⟨⟨bytes, .inl ?_⟩, start, rip⟩
    rw [start]
    exact ⟨live, by simpa only [rip] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1,
      by simp [initial], by simp [initial, intact]⟩
  exact ⟨run, fun _ _ _ valid span values s start live rip =>
    run { s with memory := load (patch _ _) s.memory } start live rip
      (LinkedFlow.bound values valid span _)⟩

/-- Without syscall cuts, every finite run that cannot issue another
instruction has either stopped on a SIMD instruction or executed the
outer RET. No termination premise is built into the graph check. -/
theorem Verified.terminal {addr bias peak : Nat} {g : Graph} {s t : State}
    (cert : Verified addr bias g peak false)
    (start : context s = some initial) (live : (cpu s).stopped = false)
    (rip : (cpu s).rip.toNat = addr + bias) (bytes : LinkedFlow.Bound (code g) s.memory)
    (path : Reachable (machine g) s t) (stop : issue g t = none) :
    let base := (cpu s).regs.get .rsp
    vectorStop g t ∨ (context t = none ∧ returned base ((cpu s).readMem .q base) (cpu t)) := by
  obtain ⟨_, _, _, progress, exit⟩ := (cert.1 s start live rip bytes).reachPost t path
  have done : context t = none ∨ vectorStop g t := by simpa [finished, stop] using progress
  exact done.elim (fun h => .inr ⟨h, exit h⟩) .inl

/-- Reject recursive call sites and inconsistent loop heights during
search. Acceptance depends on the replay of every proposed successor. -/
def discover (l : LinkedImage.Layout) (width : Nat → Nat) (start extent budget : Nat) :
    Option (Nat × Bool × Graph) := do
  let mut todo : List Key := [(start, initial)]
  let mut g : Graph := []
  let mut seen : Std.HashMap (Nat × Slots) Val := ∅
  let mut peak := 0
  let mut trap := false
  for _ in [:2 * budget + 2] do
    let (pc, c) :: rest := todo | break
    todo := rest
    if let some off := seen[(pc, c.2)]? then
      guard (off == c.1)
      continue
    seen := seen.insert (pc, c.2) c.1
    let n := width pc
    guard (0 < n && n ≤ 15)
    let bs ← LinkedImage.project l pc n
    let i ← decode bs
    let nr := BitVec.ofNat 64 (pc+n)
    let localPC := start ≤ pc && pc < start+extent
    guard (!localPC || pc+n ≤ start+extent)
    let depth := (-c.1).toNat
    peak := max peak depth
    match i with
    | .call _ =>
      guard (!c.2.any fun s => s.2 == nr)
      peak := max peak (depth + 8)
    | .push _ => peak := max peak (depth + 8)
    | .store _ k _ | .spillXmm _ k _ => peak := max peak (-(c.1+k)).toNat
    | .syscall => trap := true
    | _ => pure ()
    guard (peak < 2^63 && allowed peak trap c nr i)
    g := ((pc, c), bs) :: g
    todo := targets c nr i ++ todo
  g := g.mergeSort fun a b => a.1.1 ≤ b.1.1
  guard (todo.isEmpty && peak < 2^63 && check g peak trap start)
  return (peak, trap, g)

abbrev Row := Nat × Nat × List (Nat × Nat) × List Nat

def graphOf (rows : List Row) : Graph :=
  rows.map fun (pc, off, slots, bs) =>
    ((pc, BitVec.ofNat 64 off, slots.map fun (k, v) => (BitVec.ofNat 64 k, BitVec.ofNat 64 v)),
      bs.map UInt8.ofNat)

def rowsOf (g : Graph) : List Row :=
  g.map fun ((pc, off, slots), bs) =>
    (pc, off.toNat, slots.map fun (k, v) => (k.toNat, v.toNat), bs.map UInt8.toNat)

open Solver.Core Solver.Machine Solver.CallGraph Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

/-- Both byte-frame and value certificates start from the emitted entry
block with actual arguments. A missing entry never satisfies the claim. -/
def AtEntry (f : Fn) (args : List Word) (rt : Rt) (claim : Control → Prop) : Prop :=
  ∃ x, enter f args rt = some x ∧ claim x

def Paired (img : ReadOnly.Image) (index : Nat) (symbol : String)
    (addr bias : Nat) (g : Graph) (peak : Nat) : Prop :=
  Verified addr bias g peak false ∧
  ∃ body, img.lookup index = some body ∧ body.fn.name = symbol ∧
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : ReadOnly.State p d) (args : List Word) (rt : Rt),
    AtEntry body.fn args rt fun x =>
    ∀ (a z : ReadOnly.State p d) l,
      Reachable (ReadOnly.machine img p d b c) (ReadOnly.switch s c ⟨index, []⟩ x) a →
      (Solver.EndToEnd.SSA.selected (p := ReadOnly.stacked p) (d := d) b c a l z ∨
        ReadOnly.Transfer img c a l z) →
    ∀ u v : State, context u = some initial → (cpu u).stopped = false →
      (cpu u).rip.toNat = addr + bias → LinkedFlow.Bound (code g) u.memory →
      Reachable (machine g) u v →
    ∀ off, below peak off = false →
      let q := (cpu u).regs.get .rsp + off
      ∀ R : PhysicalMemory → BitVec 8 → Prop,
        R a.memory ((cpu u).mem.read q) → R z.memory ((cpu v).mem.read q)

theorem paired {img : ReadOnly.Image} {index addr bias peak : Nat} {symbol : String} {g : Graph}
    (ssa : ReadOnly.Verified img)
    (ok : ((img.lookup index).any (fun b => b.fn.name == symbol) &&
      check g peak false (addr + bias)) = true) : Paired img index symbol addr bias g peak := by
  obtain ⟨name, proof⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨body, lookup, same⟩ := (Option.any_eq_true _ _).mp name
  have elf := verified (addr := addr) (bias := bias) proof
  refine ⟨elf, body, lookup, beq_iff_eq.mp same, ?_⟩
  intro p d b c s args rt
  obtain ⟨x, start, sat⟩ := ssa index body lookup p d b c s args rt
  refine ⟨x, start, ?_⟩
  intro a z l path step u v ctx live rip bytes run off outside q R before
  have linked := elf.1 u ctx live rip bytes
  dsimp only [q]
  rw [(sat.reachPost a path l z step).1, (linked.reachPost v run).2.2.1 off outside]
  exact before

end Solver.Certificate.LinkedStack
