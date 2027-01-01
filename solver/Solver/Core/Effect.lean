/-
  Solver.Core.Effect — Typed effect interface bridging language/ISA frontends
  (C, LLVM with poison/freeze, x86, ARM) into unified machine transitions without
  flattening language-specific semantics (ADR-006).
-/
import Solver.Core.Platform
import Solver.Core.Event

namespace Solver.Core

/-- Typed effect request emitted by a local language or ISA step and handled
    by the enclosing `MachineSemantics`. -/
inductive EffectRequest where
  | load   (dom : AccessDomain) (addr : PhysAddr) (width : Nat) (ord : MemOrder)
  | store  (dom : AccessDomain) (addr : PhysAddr) (width : Nat) (val : UInt64) (ord : MemOrder)
  /-- No payload is selected by the language for a deferred poison store. -/
  | storePoison (addr : PhysAddr) (width : Nat)
  | atomic (addr : PhysAddr) (width : Nat) (val : UInt64) (ord : MemOrder)
  | fence  (ord : MemOrder)
  | sysReg (isWrite : Bool) (regId : Nat) (val : UInt64)
  | io     (dev : DeviceId) (isWrite : Bool) (addr : PhysAddr) (width : Nat) (val : UInt64)
  | call   (sym : String)
  | fault  (kind : String)
  deriving Repr, DecidableEq

/-- Response returned by the machine handler to resume a local continuation. -/
inductive EffectResponse where
  | unit
  | word (val : UInt64)
  | poison
  | faulted (kind : String)
  deriving Repr, DecidableEq

/-- Purely inductive one-step interaction outcome (zero coinduction/partiality):
    a local language step either returns, takes an internal step, or requests
    a typed machine effect with an explicit continuation state. -/
inductive LocalOutcome (LocalState Result : Type) where
  | ret (res : Result)
  | tau (next : LocalState)
  | vis (req : EffectRequest) (cont : EffectResponse → LocalState)

end Solver.Core
