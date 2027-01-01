import Solver.Machine.Device.PolledOutput

/-! Port specialization of synchronous polled output. Physical transmission
requires conformance of the external device. -/
namespace Solver.Machine.SerialPort
open Solver.Core

structure Config where
  base : UInt16
  status : UInt16
  mask : UInt8

def Config.polled (c : Config) : PolledOutput.Config := ⟨.pio c.base c.status, c.mask⟩

def Config.valid (c : Config) : Bool := c.base != c.status && c.mask != 0

theorem valid_polled (c : Config) : c.polled.valid = c.valid := by
  apply Bool.eq_iff_iff.mpr
  simp [PolledOutput.Config.valid, PolledOutput.Config.data, PolledOutput.Config.status,
    Config.polled, Config.valid, UInt16.toUInt64_inj]

def Config.bank (c : Config) : DeviceConfig := c.polled.bank

def Config.ready (c : Config) : UInt8 → Bool := c.polled.ready

def poll (c : Config) (i : CpuId) (v : UInt8) : Label :=
  .vis (.portIn i c.status 1 v.toUInt64)

def send (c : Config) (i : CpuId) (v : UInt8) : Label :=
  .vis (.portOut i c.base 1 v.toUInt64)

/-- Port labels carry no device id. -/
def observe (c : Config) (i : CpuId) := PolledOutput.observe c.polled i 0

def trace (c : Config) (i : CpuId) := PolledOutput.trace c.polled i 0

theorem trace_cons (c : Config) (i : CpuId) (v b : UInt8) (vs bs : List UInt8) :
    trace c i (v :: vs) (b :: bs) = poll c i v ::
      (if c.ready v then send c i b :: trace c i vs bs else trace c i vs (b :: bs)) := by
  unfold trace Config.ready
  rw [PolledOutput.trace]
  cases c.polled.ready v <;> simp [PolledOutput.poll, PolledOutput.send, Bus.Access.event,
    PolledOutput.Config.space, PolledOutput.Config.data, PolledOutput.Config.status, poll, send,
    Config.polled]

theorem observed (c : Config) (i : CpuId) (vs bs : List UInt8) :
    observe c i (trace c i vs bs) = bs.take (vs.countP c.ready) :=
  PolledOutput.observed c.polled i 0 vs bs

theorem complete (c : Config) (i : CpuId) (vs bs : List UInt8)
    (enough : bs.length ≤ vs.countP c.ready) :
    observe c i (trace c i vs bs) = bs :=
  PolledOutput.complete c.polled i 0 vs bs enough

theorem read (c : Config) (s : Bank) (v : UInt8) :
    Bus.issue c.bank.spec s [] ⟨.pio, c.status.toUInt64, 1, v.toUInt64, false⟩ =
      some (s, []) :=
  PolledOutput.read c.polled s v

theorem write (c : Config) (ok : c.valid = true) (s : Bank) (b : UInt8) :
    ∃ t, Bus.issue c.bank.spec s [] ⟨.pio, c.base.toUInt64, 1, b.toUInt64, true⟩ =
      some (t, []) :=
  PolledOutput.write c.polled ((valid_polled c).trans ok) s b

end Solver.Machine.SerialPort
