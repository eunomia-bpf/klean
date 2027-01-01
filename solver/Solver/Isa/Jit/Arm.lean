import Solver.Isa.Jit.Effect

/-! AArch64 scalar rows checked against the upstream decoder. Only
non-flag-setting arithmetic and unsigned-offset integer transfers are
selected here. The register file includes SP, with ZR handled by operand. -/
namespace Solver.Isa.Jit.A64
open Solver.Core

abbrev Reg := BitVec 5

inductive Code where
  | reg (sf sub : BitVec 1) (d n m : Reg)
  | imm (sf sub : BitVec 1) (d n : Reg) (v : BitVec 12)
  | mov (load wide : Bool) (r base : Reg) (v : BitVec 12)
  | branch (i : Compare_branch_cls)
  | direct (link : Bool) (v : BitVec 26)
  | exit (r : Reg)

def family : Code → Family
  | .reg sf .. => if sf = 1 then .alu64Reg else .alu32
  | .imm sf .. => if sf = 1 then .alu64Imm else .alu32
  | .mov true .. => .load | .mov false .. => .store
  | .branch .. => .branch
  | .direct true .. => .call | .direct false .. => .jump | .exit .. => .exit

def instr : Code → ArmInst
  | .reg sf sub d n m => .DPR (.Add_sub_shifted_reg
    { sf, op := sub, S := 0, shift := 0, Rm := m, imm6 := 0, Rn := n, Rd := d })
  | .imm sf sub d n v => .DPI (.Add_sub_imm
    { sf, op := sub, S := 0, sh := 0, imm12 := v, Rn := n, Rd := d })
  | .mov load wide r base v => .LDST (.Reg_unsigned_imm
    { size := if wide then 3 else 2, V := 0, opc := if load then 1 else 0,
      imm12 := v, Rn := base, Rt := r })
  | .branch i => .BR (.Compare_branch i)
  | .direct link v => .BR (.Uncond_branch_imm { op := if link then 1 else 0, imm26 := v })
  | .exit r => .BR (.Uncond_branch_reg { opc := 2, op2 := 31, op3 := 0, Rn := r, op4 := 0 })

def word : Bytes → Option (BitVec 32)
  | [a,b,c,d] => some (d ++ c ++ b ++ a)
  | _ => none

def decode (bs : Bytes) := (word bs).bind decode_raw_inst

def observe (s : ArmState) : Snapshot Reg :=
  ⟨read_pc s, fun r => read_gpr 64 r s, fun a => read_mem a s⟩

def stores (a : Word) : (n : Nat) → BitVec (n * 8) → Writes
  | 0, _ => []
  | n + 1, v => (a, v.extractLsb' 0 8) :: stores (a + 1) n ((v >>> 8).setWidth (n * 8))

theorem write_bytes (s : ArmState) (a : Word) (n : Nat) (v : BitVec (n * 8)) :
    (fun x => read_mem x (write_mem_bytes n a v s)) =
      patch (fun x => read_mem x s) (stores a n v) := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    rw [write_mem_bytes, stores, patch, ih]
    congr 1

private def put (d : Reg) (v : Word) : Option (Reg × Word) :=
  if d = 31#5 then none else some (d, v)

private def arith {n : Nat} (sub : BitVec 1) (a b : BitVec n) : Word :=
  (AddWithCarry a (if sub = 1 then ~~~b else b) (if sub = 1 then 1 else 0)).1.setWidth 64

def effect (op : Code) (s : ArmState) : Delta Reg :=
  let pc := read_pc s
  let next := pc + 4
  match op with
  | .reg sf sub d n m =>
    let w := 32 <<< sf.toNat
    let v := arith sub (read_gpr_zr w n s) (read_gpr_zr w m s)
    { pc := next, dst := put d v }
  | .imm sf sub d n v =>
    let w := if sf = 1 then 64 else 32
    let imm := 0#52 ++ v
    let b := if sub = 1 then ~~~imm else imm
    let result := AddWithCarry (read_gpr w n s) (b.setWidth w) (if sub = 1 then 1 else 0)
    { pc := next, dst := some (d, result.1.setWidth 64) }
  | .mov load wide r base v =>
    let a := read_gpr 64 base s + (v.setWidth 64 <<< (if wide then 3 else 2 : Nat))
    let n := if wide then 8 else 4
    if load then { pc := next, dst := put r ((read_mem_bytes n a s).setWidth 64) }
    else { pc := next, writes := stores a n (read_gpr_zr (n * 8) r s) }
  | .branch i =>
    { pc := if BR.Compare_branch_inst.condition_holds i s then
        pc + (i.imm19 ++ 0#2).signExtend 64 else next }
  | .direct link v =>
    { pc := pc + (v ++ 0#2).signExtend 64, dst := if link then some (30, next) else none }
  | .exit r => { pc := read_gpr 64 r s }

def valid : Code → ArmState → Prop
  | .mov _ _ _ base _, s => ¬ (base = 31#5 ∧ ¬ CheckSPAlignment s)
  | _, _ => True

private theorem reg_write (s : ArmState) (d i : Reg) (v : Word) :
    r (.GPR i) (w (.GPR d) v s) = if i = d then v else r (.GPR i) s := by
  by_cases h : i = d
  · subst i
    simp [state_simp_rules]
  · rw [r_of_w_different (by simp [h]), ite_eq_right h]

theorem step_effect (op : Code) (s : ArmState) (live : read_err s = .None) (ok : valid op s) :
    read_err (exec_inst (instr op) s) = .None ∧
    observe (exec_inst (instr op) s) = (effect op s).apply (observe s) := by
  cases op with
  | branch i | exit i =>
    simp [instr, exec_inst, observe, effect, Delta.apply, patch, state_simp_rules, read_mem_of_w, ← live]
  | direct link v =>
    cases link <;>
      simp [instr, exec_inst, observe, effect, Delta.apply, patch, state_simp_rules, reg_write, read_mem_of_w, ← live]
  | reg sf sub d n m =>
    by_cases hd : d = 31#5 <;>
      simp [instr, exec_inst, observe, effect, Delta.apply, patch, put, hd, arith,
        state_simp_rules, reg_write, read_mem_of_w, ← live]
  | imm sf sub d n v =>
    by_cases hs : sub = 1#1 <;> by_cases hd : d = 31#5 <;>
      simp [instr, exec_inst, observe, effect, Delta.apply, patch, hd, hs,
        state_simp_rules, reg_write, read_mem_of_w, ← live]
  | mov load wide r base v =>
    simp only [valid] at ok
    cases load <;> cases wide <;> by_cases hr : r = 31#5 <;>
      simp [instr, exec_inst, observe, effect, Delta.apply, patch, put, hr, ok,
        state_simp_rules, reg_write, read_mem_of_w, ← live, write_bytes] <;> rfl

theorem fetched {op : Code} {bs : Bytes} {s : ArmState}
    (checked : decode bs = some (instr op)) (live : read_err s = .None)
    (bound : fetch_inst (read_pc s) s = word bs) :
    stepi s = exec_inst (instr op) s := by
  unfold decode at checked
  cases h : word bs with
  | none => simp [h] at checked
  | some w =>
    rw [h] at checked
    exact Klean.Isa.Arm.stepi_decode live (bound.trans h) checked

open Solver.Machine.Arch.Arm in
def backend (p : Platform) : Backend (platform p) Code Reg where
  family := family
  check op bs := decide (decode bs = some (instr op))
  ready op bs a := fetch_inst (read_pc a.isa) a.isa = word bs ∧ valid op a.isa
  live a := read_err a.isa = .None
  observe a := observe a.isa
  execute _ a := { a with isa := stepi a.isa }
  effect op a := effect op a.isa
  correct := by
    intro op bs a checked h live
    have eq := fetched (op := op) (bs := bs) (of_decide_eq_true checked) live h.1
    change read_err (stepi a.isa) = .None ∧ observe (stepi a.isa) = _
    rw [eq]
    exact step_effect op a.isa live h.2

end Solver.Isa.Jit.A64
