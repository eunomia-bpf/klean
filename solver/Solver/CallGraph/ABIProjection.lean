/-! Integer calling conventions at caller boundaries (before CALL and after RET).
The saved return address inside a callee need not be in a register. The
observable return site is the PC reached after consuming that address. -/
namespace Solver.CallGraph

structure ABIProjection (Reg S : Type) where
  argRegs : List Reg
  resultRegs : List Reg
  calleeSaved : List Reg
  callerSaved : List Reg
  disjoint : ∀ r ∈ calleeSaved, r ∉ callerSaved
  stackPtr : S → Nat
  regValue : S → Reg → Nat
  aligned : S → Prop
  returnSite : S → Nat

variable {Reg S F : Type}

def ABIProjection.PreservesCalleeSaved (a : ABIProjection Reg S) (s t : S) : Prop :=
  ∀ r ∈ a.calleeSaved, a.regValue t r = a.regValue s r

/-- A frame can include arbitrary private data and an arbitrarily deep
continuation stack. Only the selected observation must be invariant. -/
structure CallFrame (a : ABIProjection Reg S) (frame : S → F)
    (s t : S) (site : Nat) : Prop where
  entry : a.aligned s
  exit : a.aligned t
  stack : a.stackPtr t = a.stackPtr s
  saved : a.PreservesCalleeSaved s t
  intact : frame t = frame s
  linked : a.returnSite t = site

def ABIProjection.hasValues (a : ABIProjection Reg S) (s : S)
    (rs : List Reg) (vs : List Nat) : Prop :=
  (rs.take vs.length).map (a.regValue s) = vs

/-- Total deterministic summary at an invocation. The register equations
also check the arity. A stuck body cannot establish a summary. -/
def Returns (a : ABIProjection Reg S) (frame : S → F) (run : S → Option S)
    (s : S) (site : Nat) (args results : List Nat) : Prop :=
  a.hasValues s a.argRegs args ∧ ∃ t, run s = some t ∧
    CallFrame a frame s t site ∧ a.hasValues t a.resultRegs results

variable {a : ABIProjection Reg S} {frame : S → F} {s t : S}
  {run : S → Option S} {site : Nat} {args results : List Nat}

theorem typed_call_frame
    (input : a.hasValues s a.argRegs args) (exec : run s = some t)
    (output : a.hasValues t a.resultRegs results)
    (entry : a.aligned s) (exit : a.aligned t)
    (stack : a.stackPtr t = a.stackPtr s)
    (writes : ∀ r, r ∉ a.callerSaved → a.regValue t r = a.regValue s r)
    (intact : frame t = frame s) (linked : a.returnSite t = site) :
    Returns a frame run s site args results :=
  ⟨input, t, exec, ⟨entry, exit, stack, fun r h => writes r (a.disjoint r h),
    intact, linked⟩, output⟩

/-- The continuation is reached only through its own return PC. -/
def linkedCall (a : ABIProjection Reg S) (enter : S → S)
    (body resume : S → Option S) (link : Nat) (initial : S) : Option S := do
  let back ← body (enter initial)
  if a.returnSite back = link then resume back else none

/-- Compose any verified inner invocation, including another linked call.
The prologue and epilogue may adjust SP, change the argument/result lists
and extend the protected frame. The epilogue sees only the summary. -/
theorem nested_call_compose {G : Type} {inner : S → G} {enter : S → S}
    {body resume : S → Option S} {link : Nat} {xs ys : List Nat}
    (input : a.hasValues s a.argRegs args) (entry : a.aligned s)
    (save : a.PreservesCalleeSaved s (enter s))
    (callee : Returns a inner body (enter s) link xs ys)
    (leave : ∀ b, CallFrame a inner (enter s) b link →
      a.hasValues b a.resultRegs ys →
      ∃ u, resume b = some u ∧ a.aligned u ∧ a.stackPtr u = a.stackPtr s ∧
        a.PreservesCalleeSaved b u ∧ frame u = frame s ∧
        a.returnSite u = site ∧ a.hasValues u a.resultRegs results) :
    Returns a frame (linkedCall a enter body resume link) s site args results := by
  obtain ⟨_, b, step, ok, values⟩ := callee
  obtain ⟨u, ret, aligned, sp, keep, rest, pc, out⟩ := leave b ok values
  refine ⟨input, u, ?_, ⟨entry, aligned, sp, ?_, rest, pc⟩, out⟩
  · simp [linkedCall, step, ok.linked, ret]
  · exact fun r h => (keep r h).trans ((ok.saved r h).trans (save r h))

/-- Integer register file with a separately projected stack pointer. -/
structure ABIState (Reg F : Type) where
  regs : Reg → Nat
  sp : Nat
  pc : Nat
  frame : F

inductive AMD64 where
  | rax | rbx | rcx | rdx | rsi | rdi | rbp | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq

def sysVAMD64 (F : Type) : ABIProjection AMD64 (ABIState AMD64 F) where
  argRegs := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]
  resultRegs := [.rax, .rdx]
  calleeSaved := [.rbx, .rbp, .r12, .r13, .r14, .r15]
  callerSaved := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]
  disjoint := by intro r; cases r <;> simp
  stackPtr := ABIState.sp
  regValue := ABIState.regs
  aligned s := s.sp % 16 = 0
  returnSite := ABIState.pc

/-- AAPCS64 integer PCS on platforms where x18 is a temporary.
x30 is the link register. SP is separate from x0 through x30. -/
def aarch64 (F : Type) : ABIProjection (Fin 31) (ABIState (Fin 31) F) where
  argRegs := [0, 1, 2, 3, 4, 5, 6, 7]
  resultRegs := [0, 1]
  calleeSaved := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
  callerSaved := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 30]
  disjoint := by decide
  stackPtr := ABIState.sp
  regValue := ABIState.regs
  aligned s := s.sp % 16 = 0
  returnSite := ABIState.pc

end Solver.CallGraph
