import X86.Semantics

/-! Scalar fall-through witnesses indexed by the actual decoded operation.
The optional destination is a conservative GPR footprint, including byte
writes. Memory operands are allowed as sources and for non-writing tests. -/
namespace Solver.Isa.Jit.X64
open X86

inductive ScalarForm : Op → Option GPR → Prop where
  | landing : ScalarForm .endbr64 none
  | nop : ScalarForm (.nop a) none
  | mov : ScalarForm (.mov z (.reg d h) a) (some d)
  | extend : ScalarForm (.movx k z w d a) (some d)
  | lea : ScalarForm (.lea z d a) (some d)
  | select : ScalarForm (.setcc k (.reg d h)) (some d)
  | choose : ScalarForm (.cmov k z d a) (some d)
  | binary : ScalarForm (.bin k z (.reg d h) a) (some d)
  | compare : wellFormed2 a b = true → ScalarForm (.bin .cmp z a b) none
  | test : wellFormed2 a b = true → ScalarForm (.bin .test z a b) none
  | unary : ScalarForm (.un k z (.reg d h)) (some d)
  | shift : ScalarForm (.shift k z (.reg d h) amt) (some d)
  | rotate : ScalarForm (.rot k z (.reg d h) amt) (some d)
  | multiply : imulrEncodable z = true → ScalarForm (.imulr z d src imm) (some d)

structure Footprint (op : Op) where
  dst : Option GPR
  form : ScalarForm op dst

/-- No memory-destination updates, implicit stack operations or transfers. -/
def footprint : (op : Op) → Option (Footprint op)
  | .endbr64 => some ⟨none, .landing⟩
  | .nop _ => some ⟨none, .nop⟩
  | .mov _ (.reg d _) _ => some ⟨some d, .mov⟩
  | .movx _ _ _ d _ => some ⟨some d, .extend⟩
  | .lea _ d _ => some ⟨some d, .lea⟩
  | .setcc _ (.reg d _) => some ⟨some d, .select⟩
  | .cmov _ _ d _ => some ⟨some d, .choose⟩
  | .bin .cmp _ a b => if h : wellFormed2 a b then some ⟨none, .compare h⟩ else none
  | .bin .test _ a b => if h : wellFormed2 a b then some ⟨none, .test h⟩ else none
  | .bin _ _ (.reg d _) _ => some ⟨some d, .binary⟩
  | .un _ _ (.reg d _) => some ⟨some d, .unary⟩
  | .shift _ _ (.reg d _) _ => some ⟨some d, .shift⟩
  | .rot _ _ (.reg d _) _ => some ⟨some d, .rotate⟩
  | .imulr z d _ _ => if h : imulrEncodable z then some ⟨some d, .multiply h⟩ else none
  | _ => none

set_option maxHeartbeats 2000000 in
theorem ScalarForm.frame {op : Op} {dst : Option GPR} (f : ScalarForm op dst)
    (s : Cpu) (n : Nat) (live : s.stopped = false) (legal : op.lockIllegal = false) :
    let t := X86.step ⟨op, n⟩ s
    t.mem = s.mem ∧ t.rip = s.rip + BitVec.ofNat 64 n ∧ t.stopped = false ∧
      ∀ r, dst ≠ some r → t.regs.get r = s.regs.get r := by
  cases f with
  | landing | nop =>
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    exact ⟨rfl, rfl, live, fun _ _ => rfl⟩
  | compare ok | test ok =>
    simp only [X86.step, live, legal, ok, Bool.not_true, Bool.false_eq_true, ite_false]
    exact ⟨rfl, rfl, live, fun _ _ => rfl⟩
  | binary | unary =>
    simp only [X86.step, live, legal, wellFormed2, Operand.isMem, Bool.false_and,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false]
    split <;> refine ⟨rfl, rfl, live, fun r ne => ?_⟩ <;>
      first | rfl | exact Regs.get_set_ne _ _ _ _ (fun e => ne (congrArg some e))
  | shift | rotate =>
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    split <;> split <;> refine ⟨rfl, rfl, live, fun r ne => ?_⟩ <;>
      exact Regs.get_set_ne _ _ _ _ (fun e => ne (congrArg some e))
  | multiply ok =>
    simp only [X86.step, live, legal, ok, Bool.not_true, Bool.false_eq_true, ite_false]
    exact ⟨rfl, rfl, live, fun _ ne => Regs.get_set_ne _ _ _ _ (fun e => ne (congrArg some e))⟩
  | mov | extend | lea | select | choose =>
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    exact ⟨rfl, rfl, live, fun _ ne => Regs.get_set_ne _ _ _ _ (fun e => ne (congrArg some e))⟩

end Solver.Isa.Jit.X64
