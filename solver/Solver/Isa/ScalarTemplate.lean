import Solver.Isa.AsmDischarge

/-! Canonical sequential effects. Allocation, fault delivery and changes to
embedded immediates after loading are separate obligations. -/
namespace Solver.Isa.ScalarTemplate
open X86 Klean.Isa.IsaDischarge

inductive Part where
  | shr (dst : GPR) (count : BitVec 8)
  | mask (dst : GPR) (value : Val)
  | sum (carry : Bool) (dst : GPR) (src : Operand)
  | testCount

def Part.op : Part → Op
  | .shr dst n => .shift .shr .d (.reg dst) (.imm8 n)
  | .mask dst v => .bin .and .d (.reg dst) (.imm v)
  | .sum carry dst src => .bin (if carry then .adc else .add) .q (.reg dst) src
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

end Solver.Isa.ScalarTemplate
