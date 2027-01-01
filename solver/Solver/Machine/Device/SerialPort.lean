import Solver.Machine.Bus

/-! Synchronous byte output and sampled status. The observable ends at the
bus. Physical transmission requires conformance of the external device. -/
namespace Solver.Machine.SerialPort
open Solver.Core

structure Config where
  base : UInt16
  status : UInt16
  mask : UInt8

def Config.valid (c : Config) : Bool := c.base != c.status && c.mask != 0

def Config.bank (c : Config) : DeviceConfig where
  name := "polled byte stream"
  registers := [⟨.pio, c.status.toUInt64, 1, 0, false, false, false, true⟩,
                ⟨.pio, c.base.toUInt64, 1, 0, false, false, false, false⟩]
  dmaFirst := 0
  dmaLast := 0
  dmaRead := false
  dmaWrite := false
  vector := 0
  completionBeforeIrq := false
  resettable := false
  cancellable := false

def Config.ready (c : Config) (v : UInt8) : Bool := v &&& c.mask != 0

def poll (c : Config) (i : CpuId) (v : UInt8) : Label :=
  .vis (.portIn i c.status 1 v.toUInt64)

def send (c : Config) (i : CpuId) (v : UInt8) : Label :=
  .vis (.portOut i c.base 1 v.toUInt64)

def observe (c : Config) (i : CpuId) (tr : Trace) : List UInt8 :=
  tr.filterMap fun
    | .vis (.portOut j addr 1 v) => if j == i && addr == c.base then some v.toUInt8 else none
    | _ => none

/-- One status sample per poll, including unsuccessful retries. Exhausting
the supplied samples stops the observation without issuing another write. -/
def trace (c : Config) (i : CpuId) : List UInt8 → List UInt8 → Trace
  | v :: vs, b :: bs => poll c i v :: (if c.ready v then send c i b :: trace c i vs bs
                                        else trace c i vs (b :: bs))
  | _, _ => []

theorem observed (c : Config) (i : CpuId) (vs bs : List UInt8) :
    observe c i (trace c i vs bs) = bs.take (vs.countP c.ready) := by
  induction vs generalizing bs with
  | nil => simp [trace, observe]
  | cons v vs ih =>
    cases bs with
    | nil => simp [trace, observe]
    | cons b bs =>
      simp only [observe, Bool.and_eq_true, beq_iff_eq] at *
      cases h : c.ready v <;> simp [trace, h, poll, send, ih]

theorem complete (c : Config) (i : CpuId) (vs bs : List UInt8)
    (enough : bs.length ≤ vs.countP c.ready) :
    observe c i (trace c i vs bs) = bs := by
  rw [observed, List.take_of_length_le enough]

theorem read (c : Config) (s : Bank) (v : UInt8) :
    Bus.issue c.bank.spec s [] ⟨.pio, c.status.toUInt64, 1, v.toUInt64, false⟩ =
      some (s, []) := by
  have fit : v.toNat < 256 := v.toBitVec.isLt
  simp [Bus.issue, Config.bank, DeviceConfig.spec, Register.fits, DeviceConfig.read,
    show (Space.pio == Space.pio) = true from rfl, guard, fit]

theorem write (c : Config) (ok : c.valid = true) (s : Bank) (b : UInt8) :
    ∃ t, Bus.issue c.bank.spec s [] ⟨.pio, c.base.toUInt64, 1, b.toUInt64, true⟩ =
      some (t, []) := by
  have fit : b.toNat < 256 := b.toBitVec.isLt
  have ne : c.status ≠ c.base := by simp [Config.valid] at ok; exact Ne.symm ok.1
  have diff : (c.status.toUInt64 == c.base.toUInt64) = false := by
    simp only [beq_eq_false_iff_ne]
    exact fun h => ne (UInt16.toUInt64_inj.mp h)
  simp [Bus.issue, Config.bank, DeviceConfig.spec, Register.fits, List.find?,
    show (Space.pio == Space.pio) = true from rfl, guard, fit, diff]

end Solver.Machine.SerialPort
