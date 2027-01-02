import Solver.Isa.AsmDischarge
import Solver.Isa.Transfer
import Solver.Isa.RepeatStore

/-! Canonical sequential effects. Allocation, fault delivery and changes to
embedded immediates after loading are separate obligations. -/
namespace Solver.Isa.ScalarTemplate
open X86 Klean.Isa.IsaDischarge

inductive Part where
  | shr (dst : GPR) (count : BitVec 8)
  | mask (dst : GPR) (value : Val)
  | sum (carry : Bool) (dst : GPR) (src : Operand)
  | move (dst src : GPR)
  | here
  | transfer (exchange : Bool)
  | testCount

def Part.op : Part → Op
  | .shr dst n => .shift .shr .d (.reg dst) (.imm8 n)
  | .mask dst v => .bin .and .d (.reg dst) (.imm v)
  | .sum carry dst src => .bin (if carry then .adc else .add) .q (.reg dst) src
  | .move dst src => .mov .q (.reg dst) (.reg src)
  | .here => .lea .q .rax { ripRel := true }
  | .transfer exchange =>
    let dst := Operand.mem { base := some .rdi }
    if exchange then .xchg .d dst (.reg .rax) else .mov .d dst (.reg .rax)
  | .testCount => .bin .test .q (.reg .rcx) (.reg .rcx)

def Part.apply (len : Nat) (s : Cpu) : Part → Cpu
  | .shr dst count =>
    let n := Flags.shiftCount .d count
    let x := s.getReg .d dst
    let v := Value.trunc .d x >>> n
    let t := if n == 0 then s else
      let (cf, t) := s.undefBit
      let (ofl, t) := t.undefBit
      let (af, t) := t.undefBit
      t.setFlags (Flags.shiftFlags .shr .d x v n cf ofl af s.flags)
    (t.setReg .d dst v).advance len
  | .mask dst value =>
    let v := Value.trunc .d (s.getReg .d dst &&& Value.trunc .d value)
    let (af, t) := s.undefBit
    ((t.setFlags (Flags.logic .d v af s.flags)).setReg .d dst v).advance len
  | .sum carry dst src =>
    let a := s.getReg .q dst
    let b := s.readOperand .q (s.rip + BitVec.ofNat 64 len) src
    let v := if carry then Flags.adcResult .q a b s.flags.cf else Flags.addResult .q a b
    let f := if carry then Flags.adc .q a b s.flags.cf s.flags else Flags.add .q a b s.flags
    ((s.setFlags f).setReg .q dst v).advance len
  | .move dst src => (s.setReg .q dst (s.getReg .q src)).advance len
  | .here => (s.setReg .q .rax (s.rip + BitVec.ofNat 64 len)).advance len
  | .transfer exchange =>
    let a := s.regs.get .rdi
    let t := s.writeMem .d a (s.getReg .d .rax)
    (if exchange then t.setReg .d .rax (s.readMem .d a) else t).advance len
  | .testCount =>
    let n := s.getReg .q .rcx
    let (af, t) := s.undefBit
    (t.setFlags (Flags.logic .q (Value.trunc .q (n &&& n)) af s.flags)).advance len

theorem Part.checked (part : Part) (len : Nat) (legal : part.op.lockIllegal = false) :
    x86 [⟨part.op, len⟩] (fun s => part.apply len s) := by
  apply x86_one
  intro s live
  cases part with
  | sum carry dst src =>
    cases src <;> cases carry <;>
      simp [op, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked, Operand.isMem] at legal <;>
      refine ⟨?_, live⟩ <;>
      simp_all [op, apply, step, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.advance]
  | shr dst count =>
    simp [op, apply, step, live, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.advance]
    split <;> exact ⟨rfl, live⟩
  | move | here =>
    refine ⟨?_, live⟩ <;>
      simp [op, apply, step, live, wellFormed2, Operand.isMem, Cpu.readOperand,
        Cpu.writeOperand, Cpu.setRip, Cpu.advance, Ea.offset]
  | transfer exchange =>
    cases exchange <;> refine ⟨?_, live⟩ <;>
      simp [op, apply, step, live, wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand,
        Cpu.writeOperand, Cpu.setRip, Cpu.advance, Ea.offset] <;> rfl
  | mask | testCount =>
    refine ⟨?_, live⟩ <;>
      simp [op, apply, step, live, wellFormed2, Operand.isMem, Cpu.readOperand,
        Cpu.writeOperand, Cpu.setRip, Cpu.advance, Cpu.undefBit] <;> rfl

abbrev Code := List (Part × Nat)

def instr (x : Part × Nat) : Instr := ⟨x.1.op, x.2⟩

def result (xs : Code) (s : Cpu) := xs.foldl (fun c x => x.1.apply x.2 c) s

theorem checked (xs : Code) (legal : xs.all (fun x => !x.1.op.lockIllegal) = true) :
    x86 (xs.map instr) (result xs) := by
  induction xs with
  | nil => exact emptyMemoryClobber
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at legal
    exact x86_append (x.1.checked x.2 legal.1) (ih legal.2)

/-- One restartable iteration of REPE CMPSB. A mismatch exits immediately.
Exhaustion takes a final zero-count step with no memory access. -/
def compareByte (s : Cpu) : Cpu :=
  let n := s.regs.get .rcx
  if n == 0 then s.advance 2 else
    let a := s.regs.get .rsi
    let b := s.regs.get .rdi
    let stride : Val := if s.flags.df then 0 - 1 else 1
    let f := Flags.sub .b (s.readMem .b a) (s.readMem .b b) s.flags
    let t := ((s.setFlags f).setReg .q .rsi (a + stride)).setReg .q .rdi (b + stride)
    (t.setReg .q .rcx (n - 1)).setRip (if !f.zf then s.rip + 2 else s.rip)

def repeatCmp : Instr := ⟨.repstrop .repe .cmps .b, 2⟩

theorem compare_checked : x86 [repeatCmp] compareByte := by
  apply x86_one
  intro s live
  have accepted : repApplies .repe .cmps = true := rfl
  by_cases h : s.regs.get .rcx = 0#64 <;>
    simp [compareByte, repeatCmp, step, live, accepted, RepPrefix.terminates,
      stringIter, h, Cpu.advance, Cpu.setRip] <;> exact live

theorem compare_zero (s : Cpu) (zero : s.regs.get .rcx = 0) :
    (compareByte s).rip = s.rip + 2 ∧ (compareByte s).regs.get .rcx = 0 := by
  have z : s.regs.get .rcx = 0#64 := zero
  simp [compareByte, z, Cpu.advance]

private theorem byte_zf (s : Cpu) (a b : Val) :
    (Flags.sub .b (s.readMem .b a) (s.readMem .b b) s.flags).zf =
      decide (s.readMem .b a = s.readMem .b b) := by
  have byte (x y : BitVec 8) :
      ((x.setWidth 64 - y.setWidth 64) &&& 0xFF &&& 0xFF = 0#64) ↔
        x.setWidth 64 = y.setWidth 64 := by
    have hx := x.isLt
    have hy := y.isLt
    have low (v : BitVec 64) : (v &&& 0xFF &&& 0xFF).toNat = v.toNat % 256 := by
      rw [BitVec.toNat_and, BitVec.toNat_and, Nat.and_assoc, Nat.and_self]
      exact Nat.and_two_pow_sub_one_eq_mod v.toNat 8
    rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, low]
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have one (c : Val) : s.readMem .b c = (s.mem.read c).setWidth 64 := by
    change (0#64 <<< 8) ||| (s.mem.read c).setWidth 64 = _
    simp
  rw [one, one]
  exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans ((byte _ _).trans decide_eq_true_iff.symm))

/-- A mismatch consumes one count and leaves the instruction. -/
theorem compare_mismatch (s : Cpu) (more : s.regs.get .rcx ≠ 0)
    (ne : s.readMem .b (s.regs.get .rsi) ≠ s.readMem .b (s.regs.get .rdi)) :
    (compareByte s).rip = s.rip + 2 ∧
      (compareByte s).regs.get .rcx = s.regs.get .rcx - 1 := by
  have n : s.regs.get .rcx ≠ 0#64 := more
  simp [compareByte, n, byte_zf, ne, Cpu.setRip]
  rfl

/-- A match consumes one count and restarts at the instruction. -/
theorem compare_match (s : Cpu) (more : s.regs.get .rcx ≠ 0)
    (eq : s.readMem .b (s.regs.get .rsi) = s.readMem .b (s.regs.get .rdi)) :
    (compareByte s).rip = s.rip ∧
      (compareByte s).regs.get .rcx = s.regs.get .rcx - 1 := by
  have n : s.regs.get .rcx ≠ 0#64 := more
  simp [compareByte, n, byte_zf, eq, Cpu.setRip]
  rfl

/-- The canonical TEST and every repeat until fallthrough, including the
zero-length case. The induction measure is the incoming counter. -/
theorem compare_finishes (s : Cpu) (live : s.stopped = false) :
    ∃ n, let t := run (⟨Part.testCount.op, 3⟩ :: List.replicate n repeatCmp) s
         t.rip = s.rip + 5 ∧ t.stopped = false ∧ t.mem = s.mem := by
  have frame (c : Cpu) : (compareByte c).mem = c.mem := by
    simp [compareByte, Cpu.setRip, Cpu.advance]
    split <;> rfl
  have loop (fuel : Nat) (c : Cpu) (h : c.stopped = false) (bound : (c.regs.get .rcx).toNat ≤ fuel) :
      ∃ n, let t := run (List.replicate n repeatCmp) c
           t.rip = c.rip + 2 ∧ t.stopped = false ∧ t.mem = c.mem := by
    induction fuel generalizing c with
    | zero =>
      have zero : c.regs.get .rcx = 0 := BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero bound)
      refine ⟨1, ?_⟩
      simp only [List.replicate_succ, List.replicate_zero]
      rw [(compare_checked c h).1, compareByte, ite_eq_left (by simp [zero])]
      exact ⟨rfl, h, rfl⟩
    | succ fuel ih =>
      obtain ⟨eq, running⟩ := compare_checked c h
      by_cases done : (compareByte c).rip = c.rip + 2
      · refine ⟨1, ?_⟩
        simp only [List.replicate_succ, List.replicate_zero]
        rw [eq]
        exact ⟨done, running, frame c⟩
      have zero : c.regs.get .rcx ≠ 0 := by
        intro hz
        exact done (by simp [compareByte, hz, Cpu.advance])
      have nz : c.regs.get .rcx ≠ 0#64 := zero
      have back : (compareByte c).rip = c.rip := by
        simp [compareByte, nz, Cpu.setRip] at done ⊢
        exact done
      have le : (1 : Val) ≤ c.regs.get .rcx :=
        BitVec.le_def.mpr (Nat.pos_of_ne_zero (fun eq => zero (BitVec.eq_of_toNat_eq eq)))
      have dec : ((compareByte c).regs.get .rcx).toNat = (c.regs.get .rcx).toNat - 1 := by
        simp [compareByte, nz, Cpu.setRip]
        exact BitVec.toNat_sub_of_le le
      obtain ⟨n, ih⟩ := ih (compareByte c) running (by omega)
      refine ⟨n+1, ?_⟩
      rw [List.replicate_succ, show run (repeatCmp :: List.replicate n repeatCmp) c =
        run (List.replicate n repeatCmp) (run [repeatCmp] c) from rfl, eq]
      exact ⟨ih.1.trans (by rw [back]), ih.2.1, ih.2.2.trans (frame c)⟩
  obtain ⟨eq, running⟩ := Part.testCount.checked 3 rfl s live
  obtain ⟨n, hn⟩ := loop _ _ running (Nat.le_refl _)
  refine ⟨n, ?_⟩
  rw [show run (⟨Part.testCount.op, 3⟩ :: List.replicate n repeatCmp) s =
    run (List.replicate n repeatCmp) (run [⟨Part.testCount.op, 3⟩] s) from rfl, eq]
  exact ⟨hn.1.trans (by change s.rip + 3 + 2 = _; rw [BitVec.add_assoc]; rfl), hn.2⟩

/-! Canonical 16-bit code with a 32-bit address override. Use the low
EDI offset and the *loaded* segment base. DS and visible selectors are
explicit inputs because the long-mode CPU lacks them. This is the local
linear effect on a permitted, non-wrapping access. It neither loads a
descriptor nor establishes segment permissions or address translation. -/
structure Segments where
  dsBase : Val
  ds : BitVec 16
  fs : BitVec 16
  gs : BitVec 16

inductive Selector where
  | ds | fs | gs
  deriving DecidableEq

def Selector.value (v : Segments) : Selector → BitVec 16
  | .ds => v.ds
  | .fs => v.fs
  | .gs => v.gs

inductive ShortOp where
  | load (seg : Seg) (width : Size)
  | store
  | save (which : Selector)
  | setBit (index : UInt8)
  | pause
  deriving DecidableEq

/-- Canonical ModRM 07 selects AL/AX/EAX and [EDI]. Segment stores
use /3, /4, /5 and immediate BTS uses /5. Reject unused bytes. -/
def shortDecode : List UInt8 → Option ShortOp
  | [0x64, 0x67, 0x8a, 7] => some (.load .fs .b)
  | [0x64, 0x67, 0x8b, 7] => some (.load .fs .w)
  | [0x64, 0x67, 0x66, 0x8b, 7] => some (.load .fs .d)
  | [0x65, 0x67, 0x66, 0x8b, 7] => some (.load .gs .d)
  | [0x64, 0x67, 0x66, 0x89, 7] => some .store
  | [0x67, 0x8c, 0x1f] => some (.save .ds)
  | [0x67, 0x8c, 0x27] => some (.save .fs)
  | [0x67, 0x8c, 0x2f] => some (.save .gs)
  | [0x67, 0x66, 0x0f, 0xba, 0x2f, i] => if i < 32 then some (.setBit i) else none
  | [0xf3, 0x90] => some .pause
  | _ => none

def ShortOp.lower (v : Segments) (c : Cpu) : ShortOp → Op
  | .load seg sz => .mov sz (.reg .rax) (.mem { seg := some seg, disp := c.getReg .d .rdi })
  | .store => .mov .d (.mem { seg := some .fs, disp := c.getReg .d .rdi }) (.reg .rax)
  | .save sel => .mov .w (.mem { disp := v.dsBase + c.getReg .d .rdi })
      (.imm ((sel.value v).setWidth 64))
  | .setBit i => .bit .bts .d (.mem { disp := v.dsBase + c.getReg .d .rdi })
      (.imm (BitVec.ofNat 64 i.toNat))
  | .pause => .hintop .pause

def ShortOp.apply (v : Segments) (c : Cpu) (k : ShortOp) : Cpu :=
  let off := c.getReg .d .rdi
  match k with
  | .load seg sz => c.setReg sz .rax (c.readMem sz (c.segBase (some seg) + off))
  | .store => c.writeMem .d (c.fsBase + off) (c.getReg .d .rax)
  | .save sel => c.writeMem .w (v.dsBase + off) (Value.trunc .w ((sel.value v).setWidth 64))
  | .setBit i =>
    let a := v.dsBase + off
    let old := c.readMem .d a
    let n := (Value.trunc .d (BitVec.ofNat 64 i.toNat)).toNat % 32
    let (pf, t) := c.undefBit
    let (af, t) := t.undefBit
    let (sf, t) := t.undefBit
    let (ofl, t) := t.undefBit
    let t := t.setFlags { c.flags with cf := old.getLsbD n, pf, af, sf, «of» := ofl }
    t.writeMem .d a (Value.trunc .d (old ||| (BitVec.ofNat 64 1 <<< n)))
  | .pause => c

theorem short_checked (k : ShortOp) (bs : List UInt8) (ok : shortDecode bs = some k) :
    shortDecode bs = some k ∧ ∀ (v : Segments) (c : Cpu), c.stopped = false →
      step ⟨k.lower v c, bs.length⟩ c = (k.apply v c).advance bs.length ∧
      ((k.apply v c).advance bs.length).stopped = false := by
  refine ⟨ok, ?_⟩
  intro v c live
  cases k <;> refine ⟨?_, live⟩ <;>
    simp [ShortOp.lower, ShortOp.apply, step, live, Cpu.readOperand, Cpu.writeOperand,
      Operand.isMem, wellFormed2, Cpu.advance, Cpu.setRip, Cpu.undefBit,
      Ea.addr_eq_segBase_add, Ea.offset, Cpu.segBase] <;> rfl

/-- Canonical executable alignment uses one 90 byte per padding byte.
At an aligned cut the list is empty. -/
def padding (pc power : Nat) := (2^power - pc % 2^power) % 2^power

theorem aligned (pc power : Nat) :
    padding pc power < 2^power ∧ (pc + padding pc power) % 2^power = 0 := by
  have pos : 0 < 2^power := Nat.two_pow_pos _
  refine ⟨Nat.mod_lt _ pos, ?_⟩
  unfold padding
  rw [Nat.add_mod, Nat.add_mod_mod, Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt pc pos)),
    Nat.mod_self]

theorem nop_run (n : Nat) :
    x86 (List.replicate n ⟨.nop none, 1⟩) (fun c => c.advance n) := by
  induction n with
  | zero => intro c h; exact ⟨by simp [Cpu.advance], h⟩
  | succ n ih =>
    intro c h
    rw [List.replicate_succ, X86.run_cons, show step ⟨.nop none, 1⟩ c = c.advance 1 by
      simp [step, h, Cpu.advance, Cpu.setRip], (ih (c.advance 1) h).1]
    refine ⟨?_, h⟩
    simp [Cpu.advance, BitVec.add_assoc, Nat.add_comm n 1, BitVec.ofNat_add]

/-- Both register and memory allocations of an empty tied template
require the input already in the output location. There is no store. -/
theorem tied (c : Cpu) (r : GPR) (a v : Val) :
    run [] c = c ∧
    (c.getReg .q r = v → (run [] c).getReg .q r = v) ∧
    (c.readMem .q a = v → (run [] c).readMem .q a = v) :=
  ⟨rfl, id, id⟩

/-- REP MOVSB reads before writing, including for overlapping ranges.
The counter, both pointers and the restart PC are visible after each byte. -/
def copyByte (c : Cpu) : Cpu :=
  let n := c.regs.get .rcx
  if n == 0 then c.advance 2 else
    let src := c.regs.get .rsi
    let dst := c.regs.get .rdi
    let delta : Val := if c.flags.df then 0 - 1 else 1
    let t := c.writeMem .b dst (c.readMem .b src)
    ((t.setReg .q .rsi (src + delta)).setReg .q .rdi (dst + delta)).setReg .q .rcx (n - 1)

def repeatMove : Instr := ⟨.repstrop .rep .movs .b, 2⟩

theorem copy_checked : x86 [repeatMove] copyByte := by
  apply x86_one
  intro c live
  have valid : repApplies .rep .movs = true := rfl
  by_cases h : c.regs.get .rcx = 0#64 <;>
    simp [copyByte, repeatMove, step, live, valid, RepPrefix.terminates,
      stringIter, h, Cpu.advance, Cpu.setRip] <;> first | exact ⟨rfl, live⟩ | exact live

theorem copy_finishes (n : Nat) (c : Cpu) (live : c.stopped = false)
    (count : (c.regs.get .rcx).toNat = n) :
    let t := run (List.replicate (n+1) repeatMove) c
    t.rip = c.rip + 2 ∧ t.regs.get .rcx = 0 ∧ t.stopped = false := by
  induction n generalizing c with
  | zero =>
    have hz : c.regs.get .rcx = 0#64 := BitVec.eq_of_toNat_eq count
    simp only [List.replicate_succ, List.replicate_zero]
    rw [(copy_checked c live).1, copyByte, ite_eq_left (by simp [hz])]
    exact ⟨rfl, hz, live⟩
  | succ n ih =>
    have le : (1 : Val) ≤ c.regs.get .rcx := BitVec.le_def.mpr (by simp [count])
    have nz : c.regs.get .rcx ≠ 0#64 := by intro eq; simp [eq] at count
    have dec : ((copyByte c).regs.get .rcx).toNat = n := by
      simp [copyByte, nz]
      change (c.regs.get .rcx - 1).toNat = n
      rw [BitVec.toNat_sub_of_le le, count]
      rfl
    have pc : (copyByte c).rip = c.rip := by simp [copyByte, nz]
    rw [List.replicate_succ, show run (repeatMove :: List.replicate (n+1) repeatMove) c =
      run (List.replicate (n+1) repeatMove) (run [repeatMove] c) from rfl, (copy_checked c live).1]
    simpa only [pc] using ih (copyByte c) (copy_checked c live).2 dec

/-! Faultable byte strings in a five-byte patch site. The access predicate
includes translation and permission checks. A precise fault redirects the
saved PC past the padding, preserving the successfully completed prefix.
The alternative is a call, whose callee and return are separate obligations. -/

abbrev fillByte := RepeatStore.update .b
abbrev repeatStore := RepeatStore.instr .b

def repeated (fill : Bool) := if fill then repeatStore else repeatMove

def accessible (fill : Bool) (readable writable : Val → Bool) (c : Cpu) : Bool :=
  (fill || readable (c.regs.get .rsi)) && writable (c.regs.get .rdi)

inductive Outcome where
  | restart (c : Cpu)
  | complete (c : Cpu)
  | fault (c : Cpu)

/-- An exhausted count performs no access, even for invalid pointers.
The three NOP bytes belong to the old path only. -/
def attempt (fill : Bool) (readable writable : Val → Bool) (c : Cpu) : Outcome :=
  if c.regs.get .rcx == 0 then
    .complete (run (repeated fill :: List.replicate 3 ⟨.nop none, 1⟩) c)
  else if accessible fill readable writable c then .restart (step (repeated fill) c)
  else .fault (c.setRip (c.rip + 5))

theorem attempt_checked (fill : Bool) (rd wr : Val → Bool) (c : Cpu)
    (live : c.stopped = false) :
    attempt fill rd wr c =
      if c.regs.get .rcx == 0 then .complete (c.advance 5)
      else if accessible fill rd wr c then .restart (if fill then fillByte c else copyByte c)
      else .fault (c.advance 5) := by
  have h : step (repeated fill) c = (if fill then fillByte c else copyByte c) := by
    cases fill
    · exact (copy_checked c live).1
    · exact (RepeatStore.checked .b c live).1
  by_cases z : c.regs.get .rcx = 0#64
  · have done : step (repeated fill) c = c.advance 2 := by
      rw [h]
      simp [fillByte, RepeatStore.update, Solver.Machine.Arch.X86.RepeatStore.bytes, copyByte, z]
    simp only [attempt, z, run_cons, done, (nop_run 3 (c.advance 2) live).1]
    simp [Cpu.advance, BitVec.add_assoc]
  · simp [attempt, z, h, Cpu.setRip, Cpu.advance]

/-- After k completed bytes, faults preserve the exact residual count,
all registers and all prefix writes. Count exhaustion advances normally. -/
theorem prefix_outcome (fill : Bool) (rd wr : Val → Bool) (k : Nat) (c : Cpu)
    (live : c.stopped = false) (bound : k ≤ (c.regs.get .rcx).toNat) :
    let t := run (List.replicate k (repeated fill)) c
    t.rip = c.rip ∧ t.stopped = false ∧
    (t.regs.get .rcx).toNat = (c.regs.get .rcx).toNat - k ∧
    (t.regs.get .rcx = 0 → attempt fill rd wr t = .complete (t.advance 5)) ∧
    (t.regs.get .rcx ≠ 0#64 → accessible fill rd wr t = false →
      attempt fill rd wr t = .fault { t with rip := c.rip + 5 }) := by
  have progress : ∀ (n : Nat) (s : Cpu), s.stopped = false → n ≤ (s.regs.get .rcx).toNat →
      let u := run (List.replicate n (repeated fill)) s
      u.rip = s.rip ∧ u.stopped = false ∧
      (u.regs.get .rcx).toNat = (s.regs.get .rcx).toNat - n := by
    intro n
    induction n with
    | zero => exact fun s h _ => ⟨rfl, h, rfl⟩
    | succ n ih =>
      intro s h le
      have nz : s.regs.get .rcx ≠ 0#64 := by intro z; simp [z] at le
      have dec : (1 : Val) ≤ s.regs.get .rcx := BitVec.le_def.mpr (by simp; omega)
      let u := step (repeated fill) s
      have next : u.rip = s.rip ∧ u.stopped = false ∧
          u.regs.get .rcx = s.regs.get .rcx - 1 := by
        have eq : u = (if fill then fillByte s else copyByte s) := by
          cases fill
          · exact (copy_checked s h).1
          · exact (RepeatStore.checked .b s h).1
        rw [eq]
        cases fill <;> simp [fillByte, RepeatStore.update, Solver.Machine.Arch.X86.RepeatStore.store, copyByte, nz] <;> exact ⟨h, rfl⟩
      have cnt : (u.regs.get .rcx).toNat = (s.regs.get .rcx).toNat - 1 := by
        rw [next.2.2, BitVec.toNat_sub_of_le dec]; rfl
      rw [List.replicate_succ, run_cons]
      simpa only [u, next.1, cnt, Nat.sub_sub, Nat.add_comm 1 n] using
        ih u next.2.1 (by omega)
  intro t
  obtain ⟨pc, running, count⟩ := progress k c live bound
  refine ⟨pc, running, count, ?_, ?_⟩
  · intro z
    simp [attempt_checked fill rd wr t running, z]
  · intro nz fault
    have pc' : t.rip = c.rip := pc
    simp [attempt_checked fill rd wr t running, nz, fault, Cpu.advance, pc']

theorem replacement_call (s : Cpu) (d : Val) (live : s.stopped = false)
    (target : canonical (s.rip + 5 + d)) :
    step ⟨.call (.rel d), 5⟩ s =
      { s with
        rip := s.rip + 5 + d
        regs := s.regs.set .rsp (s.regs.get .rsp - 8)
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8) (s.rip + 5) } := by
  rw [Klean.Isa.Transfer.directCall s d (by simpa [Cpu.stopped] using live)]
  exact ite_eq_left target

end Solver.Isa.ScalarTemplate
