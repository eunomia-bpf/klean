import Solver.Binary.Decode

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
