import Solver.Core

namespace Solver.Machine
open Solver.Core

inductive Space where
  | mmio | pio
  deriving DecidableEq, BEq, Repr

structure Register where
  space : Space
  address : UInt64
  width : Nat
  reset : UInt64
  r2c : Bool
  w1c : Bool
  posted : Bool
  nondeterministic : Bool
  deriving Repr, DecidableEq

def Register.fits (r : Register) (v : UInt64) : Bool :=
  0 < r.width && r.width ≤ 8 && v.toNat < 2 ^ (8 * r.width)

inductive Action where
  | tick
  | complete (id : Nat) (data : UInt8)
  | raise (vector : Nat)
  | reset
  | cancel

structure DeviceSpec : Type 1 where
  name : String
  State : Type
  init : State
  addressMap : List Register
  read : State → Register → UInt64 → Option State
  write : State → Register → UInt64 → State
  transition : State → Action → State → Prop
  dmaAllowed : State → Iova → Bool → Bool
  invariant : State → Prop

inductive DeviceEvent where
  | action (a : Action)
  | access (reg : Register) (write : Bool) (v : UInt64)
  | dma (v : Iova) (write : Bool)

def DeviceSpec.behavior (d : DeviceSpec) (s : d.State) : DeviceEvent → d.State → Prop
  | .action a, t => d.transition s a t
  | .access r w v, t => r ∈ d.addressMap ∧ r.fits v = true ∧
      (if w then d.write s r v = t else d.read s r v = some t)
  | .dma v w, t => d.dmaAllowed s v w = true ∧ s = t

/-- A specification is a residual obligation for a particular implementation.
External behavior must be covered and preserve the declared invariant. -/
def DeviceSpec.assumption (d : DeviceSpec)
    (actual : d.State → DeviceEvent → d.State → Prop) : Assumption :=
  { name := d.name, kind := .deviceSpec
    proposition := d.invariant d.init ∧
      ∀ s a t, d.invariant s → actual s a t → d.behavior s a t ∧ d.invariant t }

structure DeviceConfig where
  name : String
  registers : List Register
  dmaFirst : Iova
  dmaLast : Iova
  dmaRead : Bool
  dmaWrite : Bool
  vector : Nat
  completionBeforeIrq : Bool
  resettable : Bool
  cancellable : Bool

structure Bank where
  value : Space → UInt64 → UInt64
  completions : Nat := 0
  lastData : UInt8 := 0
  active : Bool := true

namespace DeviceConfig

def initial (cfg : DeviceConfig) : Bank :=
  { value := fun space addr =>
      ((cfg.registers.find? fun r => r.space == space && r.address == addr).map Register.reset).getD 0 }

def put (s : Bank) (r : Register) (v : UInt64) : Bank :=
  { s with value := fun k a => if k = r.space ∧ a = r.address then v else s.value k a }

def read (s : Bank) (r : Register) (v : UInt64) : Option Bank := do
  guard (r.fits v && (r.nondeterministic || v == s.value r.space r.address))
  return if r.r2c then put s r 0 else s

def write (s : Bank) (r : Register) (v : UInt64) : Bank :=
  put s r (if r.w1c then s.value r.space r.address &&& (~~~v) else v)

/-- Cancellation stops new requests. Previously issued transfers still complete. -/
def advance (cfg : DeviceConfig) (s : Bank) : Action → Bank → Prop
  | .tick, t => t = s
  | .complete _ data, t => t = { s with completions := s.completions + 1, lastData := data }
  | .raise n, t => n = cfg.vector ∧ (cfg.completionBeforeIrq = true → s.completions > 0) ∧
      t = { s with completions := s.completions - 1 }
  | .reset, t => cfg.resettable = true ∧ t = cfg.initial
  | .cancel, t => cfg.cancellable = true ∧ t = { s with active := false }

def spec (cfg : DeviceConfig) : DeviceSpec where
  name := cfg.name
  State := Bank
  init := cfg.initial
  addressMap := cfg.registers
  read := read
  write := write
  transition := cfg.advance
  dmaAllowed s v w := s.active && cfg.dmaFirst ≤ v && v ≤ cfg.dmaLast &&
    (if w then cfg.dmaWrite else cfg.dmaRead)
  invariant s := ∀ r ∈ cfg.registers, r.fits (s.value r.space r.address) = true

theorem irq_requires_completion (cfg : DeviceConfig) (s t : Bank) (v : Nat)
    (ordered : cfg.completionBeforeIrq = true) (h : cfg.advance s (.raise v) t) :
    s.completions > 0 ∧ t.completions + 1 = s.completions := by
  obtain ⟨_, h, rfl⟩ := h
  have hp := h ordered
  exact ⟨hp, Nat.sub_add_cancel hp⟩

/-- Parsing never discharges the external device specification. -/
def residual (cfg : DeviceConfig) (actual : Bank → DeviceEvent → Bank → Prop) : List Assumption :=
  [cfg.spec.assumption actual]

theorem external_irq_order (cfg : DeviceConfig) (actual : Bank → DeviceEvent → Bank → Prop)
    (holds : AllAssumptionsHold (cfg.residual actual))
    (ordered : cfg.completionBeforeIrq = true) (s t : Bank) (v : Nat)
    (inv : cfg.spec.invariant s) (h : actual s (.action (.raise v)) t) :
    s.completions > 0 ∧ t.completions + 1 = s.completions :=
  cfg.irq_requires_completion s t v ordered (holds.1.2 s _ t inv h).1

end DeviceConfig
end Solver.Machine
