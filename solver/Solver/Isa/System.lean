import Solver.EndToEnd.Semantic
import Solver.Isa.X86

/-! Long-mode system instruction interface for a live ring-zero CPU.
Register validity, device side effects and exception delivery belong to
the platform. Each read or write exposes its request, even on a fault.
The interrupt shadow describes inhibition at the next instruction boundary. -/
namespace Klean.Isa.System
open _root_.X86

inductive Control where
  | cr0 | cr2 | cr3 | cr4 | cr8
  deriving DecidableEq, Repr

inductive Register where
  | msr (index : BitVec 32)
  | control (reg : Control)
  deriving DecidableEq, Repr

inductive Request where
  | read (reg : Register)
  | write (reg : Register) (value : Val)
  deriving DecidableEq, Repr

structure State where
  cpu : Cpu
  enabled : Bool
  shadow : Bool

inductive Op where
  | cli | sti | rdmsr | wrmsr | readCR (r : Control) | writeCR (r : Control)
  deriving DecidableEq, Repr

/-- Canonical CR transfers use RCX. Only the exact supported forms decode. -/
def decode : List (BitVec 8) → Option Op
  | [0xfa] => some .cli
  | [0xfb] => some .sti
  | [0x0f, 0x32] => some .rdmsr
  | [0x0f, 0x30] => some .wrmsr
  | [0x0f, code, byte] => do
    let reg ← match byte with
      | 0xc1 => some Control.cr0
      | 0xd1 => some .cr2
      | 0xd9 => some .cr3
      | 0xe1 => some .cr4
      | _ => none
    match code with
    | 0x20 => some (.readCR reg)
    | 0x22 => some (.writeCR reg)
    | _ => none
  | [0x44, 0x0f, 0x20, 0xc1] => some (.readCR .cr8)
  | [0x44, 0x0f, 0x22, 0xc1] => some (.writeCR .cr8)
  | _ => none

def index (s : State) : Register := .msr ((s.cpu.getReg .d .rcx).truncate 32)

def pair (s : State) : Val :=
  (s.cpu.getReg .d .rdx <<< 32) ||| s.cpu.getReg .d .rax

def request (s : State) : Op → Option Request
  | .cli | .sti => none
  | .rdmsr => some (.read (index s))
  | .wrmsr => some (.write (index s) (pair s))
  | .readCR r => some (.read (.control r))
  | .writeCR r => some (.write (.control r) (s.cpu.getReg .q .rcx))

/-- A failed access has no retirement state. A successful read supplies
the value from the platform. A successful write acknowledges the request. -/
structure Platform where
  read : Register → Option Val
  write : Register → Val → Bool

def retire (p : Platform) (s : State) (op : Op) (len : Nat) : Option State := do
  let c := s.cpu.advance len
  match op with
  | .cli => return ⟨c, false, false⟩
  | .sti => return ⟨c, true, !s.enabled⟩
  | _ =>
    let req ← request s op
    match req with
    | .write reg v =>
      guard (p.write reg v)
      return ⟨c, s.enabled, false⟩
    | .read reg =>
      let v ← p.read reg
      let t := match reg with
        | .msr _ => (c.setReg .d .rax v).setReg .d .rdx (v >>> 32)
        | .control _ => c.setReg .q .rcx v
      return ⟨t, s.enabled, false⟩

/-- Decoded operations record the access independently of its outcome. -/
def execute (p : Platform) (s : State) (bytes : List (BitVec 8)) :
    Option (Option Request × Option State) :=
  (decode bytes).map fun op => (request s op, retire p s op bytes.length)

theorem decoded (p : Platform) (s : State) {bytes : List (BitVec 8)} {op : Op}
    (h : decode bytes = some op) :
    execute p s bytes = some (request s op, retire p s op bytes.length) := by
  simp [execute, h]

theorem frame (p : Platform) (s t : State) (op : Op) (len : Nat)
    (h : retire p s op len = some t) :
    t.cpu.mem = s.cpu.mem ∧ t.cpu.flags = s.cpu.flags ∧
    t.cpu.rip = s.cpu.rip + BitVec.ofNat 64 len ∧ t.cpu.ms = s.cpu.ms := by
  cases op <;> simp [retire, request, index, bind, Option.bind, guard] at h
  all_goals
    try split at h <;> simp at h
  all_goals subst t <;> exact ⟨rfl, rfl, rfl, rfl⟩

def wide (c : Cpu) (hi lo : GPR) : BitVec 128 :=
  (c.getReg .q hi) ++ (c.getReg .q lo)

/-- Sequential locked CMPXCHG16B at [RSI]. The platform must supply CX16
support and writable memory on both outcomes. No inter-core ordering claim. -/
def compareExchange (c : Cpu) (access : Bool) : Option Cpu :=
  let addr := c.getReg .q .rsi
  if access && aligned16 addr then
    let old := c.readMem128 addr
    let eq := old == wide c .rdx .rax
    let t := if eq then c.writeMem128 addr (wide c .rcx .rbx)
      else (c.setReg .q .rax (old.truncate 64)).setReg .q .rdx ((old >>> 64).truncate 64)
    some ((t.setFlags { c.flags with zf := eq }).advance 5)
  else none

theorem compareExchange_sound (c : Cpu) (ok : Bool) :
    let a := c.getReg .q .rsi
    let old := c.readMem128 a
    match compareExchange c ok with
    | none => (ok && aligned16 a) = false
    | some t => (ok && aligned16 a) = true ∧ t.rip = c.rip + 5 ∧
        t.flags.zf = (old == wide c .rdx .rax) ∧
        if old == wide c .rdx .rax then
          t.mem = (c.writeMem128 a (wide c .rcx .rbx)).mem ∧ t.regs = c.regs
        else t.mem = c.mem ∧
          t.regs = ((c.setReg .q .rax (old.truncate 64)).setReg .q .rdx
            ((old >>> 64).truncate 64)).regs := by
  cases h : ok && aligned16 (c.getReg .q .rsi) with
  | false => simp only [compareExchange, h, Bool.false_eq_true, ite_false]
  | true =>
    cases eq : c.readMem128 (c.getReg .q .rsi) == wide c .rdx .rax <;>
      simp only [compareExchange, h, eq, ite_true, Bool.false_eq_true, ite_false] <;>
      exact ⟨trivial, rfl, rfl, rfl, rfl⟩

/-- Only an STI that changes IF from zero creates a new interrupt shadow. -/
theorem shadow_retire (p : Platform) (s t : State) (op : Op) (len : Nat)
    (h : retire p s op len = some t) :
    t.shadow = true → op = .sti ∧ s.enabled = false ∧ t.enabled = true := by
  cases op <;> simp [retire, request, index, bind, Option.bind, guard] at h
  all_goals try split at h <;> simp at h
  all_goals subst t <;> simp

open Solver.Core in
/-- Project a single CPU's IF and interrupt shadow. Other steps, including
fault delivery and other CPUs, must stutter on this projection or supply a
matching retirement. This premise is specific to the slice under analysis. -/
def interruptFrame {P : Solver.Core.Platform} (M : MachineSemantics P)
    (project : MachineState P → Bool × Bool) : Assumption where
  name := "interrupt-state projection"
  kind := .archPrivilege
  proposition := ∀ s l t, M.step s l t → project t = project s ∨
    ∃ p op len, ∃ a b : State, project s = (a.enabled, a.shadow) ∧ project t = (b.enabled, b.shadow) ∧
      retire p a op len = some b

open Solver.Core Solver.EndToEnd

/-- The initial projection is checked computationally. The machine-specific
frame obligation must be present in the ledger and supplied by the caller. -/
def shadowCertificate {P : Solver.Core.Platform} (M : MachineSemantics P)
    (project : MachineState P → Bool × Bool) (init : MachineState P) :
    Certificate M init #[interruptFrame M project] where
  view := View.frameLift M id M.step (fun _ _ _ h => Or.inr h)
  start := init
  represents := rfl
  safe := fun s => (project s).2 = true → (project s).1 = true
  checked := !(project init).2 || (project init).1
  needs := [0]
  sound := by
    intro start deps
    obtain ⟨a, ha, frame⟩ := deps 0 (by simp)
    have eq : interruptFrame M project = a := Option.some.inj ha
    subst a
    refine ⟨fun s => (project s).2 = true → (project s).1 = true, ?_, ?_, ?_⟩
    · intro on
      simpa [on] using start
    · intro s l t ih edge
      rcases edge with rfl | step
      · exact ih
      rcases frame s l t step with same | ⟨p, op, len, x, y, _, out, h⟩
      · rwa [same]
      rw [out]
      exact fun on => (shadow_retire p x y op len h on).2.2
    · intro s t ih he
      change t = s at he
      exact he.symm ▸ ih

theorem shadow_reachable {P : Solver.Core.Platform} {M : MachineSemantics P}
    (project : MachineState P → Bool × Bool) {init : MachineState P}
    (start : (!(project init).2 || (project init).1) = true)
    (residual : AllAssumptionsHold [interruptFrame M project]) :
    ∀ s, Reachable M init s → (project s).2 = true → (project s).1 = true := by
  let cert := shadowCertificate M project init
  let ledger : TcbLedger := ⟨#[interruptFrame M project], #[1]⟩
  have ok : checkClosure ledger [cert] = true := by
    simp [checkClosure, ledger, cert, shadowCertificate, start, TcbLedger.lookup]
  have hs : AllAssumptionsHold ledger.residual := by
    simpa [ledger, TcbLedger.residual, TcbLedger.lookup, List.range_succ] using residual
  exact fun s h => checkClosure_sound ok hs s h cert (by simp)

end Klean.Isa.System
