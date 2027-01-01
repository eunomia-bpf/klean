import Solver.Machine.Interrupt
import Solver.Core.Cpu
import Solver.Isa.Arm

/-! EL0/EL1 successful transitions. Vector selection, register access checks,
translation regime and interrupt arbitration belong to the platform. -/
namespace Solver.Machine.Arch.Arm
open Solver.Core

inductive EL where
  | el0 | el1
  deriving DecidableEq

structure PState where
  level : EL
  daif : BitVec 4

structure State where
  isa : ArmState
  status : PState
  spsr : PState
  elr : BitVec 64
  far : VirtAddr
  esr : UInt64
  ttbr0 : UInt64
  ttbr1 : UInt64
  sctlr : UInt64

def platform (p : Platform) : Platform :=
  { p with archId := .aarch64, ArchState := State }

def deliverable (a : State) : Bool := !a.status.daif[1]

def mask (a : State) (bits : BitVec 4) (set : Bool) : State :=
  let d := a.status.daif
  { a with isa := write_pc (read_pc a.isa + 4) a.isa,
           status := { a.status with daif := if set then d ||| bits else d &&& ~~~bits } }

def enter (a : State) (target : BitVec 64) : State :=
  { a with spsr := a.status, elr := read_pc a.isa, status := ⟨.el1, 15⟩,
           isa := write_pc target a.isa }

def eret (a : State) : State := { a with status := a.spsr, isa := write_pc a.elr a.isa }

theorem enter_return (a : State) (target : BitVec 64) :
    deliverable (enter a target) = false ∧ (eret (enter a target)).status = a.status ∧
    read_pc (eret (enter a target)).isa = read_pc a.isa := by
  exact ⟨by simp [deliverable, enter], rfl, by simp [eret, enter, state_simp_rules]⟩

inductive Op where
  | daif (bits : BitVec 4) (set : Bool)
  | abort (target : BitVec 64) (va : VirtAddr) (syndrome : UInt64) (vector : Nat)
  | irq (target : BitVec 64) (vector : Nat)
  | eret

variable {p : Platform}

def rule (valid : CpuId → CpuState (platform p) → Op → Prop) : CpuRule (platform p) :=
  fun i c l d =>
    let a : State := c.arch
    ∃ op, valid i c op ∧
      match op with
      | .daif bits set => a.status.level = .el1 ∧ l = .tau ∧ d = { c with arch := mask a bits set }
      | .abort target va syndrome v =>
        l = .vis (.exceptionEnter i v syndrome) ∧
        d = { c with arch := { enter a target with far := va, esr := syndrome } }
      | .irq target v =>
        deliverable a = true ∧ l = .vis (.irqDeliver i v) ∧ d = { c with arch := enter a target }
      | .eret => a.status.level = .el1 ∧ l = .vis (.exceptionReturn i) ∧ d = { c with arch := eret a }

theorem delivery_unmasked (valid : CpuId → CpuState (platform p) → Op → Prop)
    (i : CpuId) (c d : CpuState (platform p)) (v : Nat)
    (step : rule valid i c (.vis (.irqDeliver i v)) d) :
    deliverable c.arch = true := by
  obtain ⟨op, _, h⟩ := step
  cases op <;> simp_all

/-- EL1 IRQ entry uses DAIF.I and has no STI-style inhibition. The platform
must preserve ELR and SPSR across nested exceptions and validate ERET. -/
def irqPorts (n : Nat) (vector : Nat → State → BitVec 64) : Interrupt.Ports (platform p) where
  cpuCount := n
  enabled c := deliverable c.arch
  shadow _ := false
  enter v c := { c with arch := enter c.arch (vector v c.arch) }
  resume _ c := { c with arch := eret c.arch }

theorem irq_roundtrip (n : Nat) (vector : Nat → State → BitVec 64)
    (c : CpuState (Interrupt.platform (platform p))) (v : Nat) :
    let q := irqPorts (p := p) n vector
    let t := q.enter v c
    let u := q.resume v t
    q.enabled t = false ∧ (u.arch : State).status = (c.arch : State).status ∧
      read_pc (u.arch : State).isa = read_pc (c.arch : State).isa ∧ u.control = c.control := by
  obtain ⟨mask, status, pc⟩ := enter_return c.arch (vector v c.arch)
  exact ⟨mask, status, pc, rfl⟩

end Solver.Machine.Arch.Arm
