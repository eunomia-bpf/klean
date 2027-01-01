import Solver.EndToEnd.PolledCopy

namespace PolledWidthTest
open Solver.Core Solver.Machine Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8

def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- A mapped four-byte source and destination. The destination permits only
-- byte 0, so the copy completes one byte and faults at virtual 61.
def q : UserCopy.Request :=
  ⟨{ window 7 with permit := fun v _ => v < 9 },
   { window 60 with permit := fun v _ => v == 60 }⟩

-- Sender translations walk from 160 to the copied destination byte 60.
def sender : UserCopy.Window :=
  { window 160 with table := fun v => some (v.addr - 100) }

def short : UserCopy.Result := UserCopy.run q ram 2

def pio : PolledOutput.Config := ⟨.pio 5 6, 2⟩
def pioPoll : Label := .vis (.portIn 1 6 1 2)
def pioSend : Label := .vis (.portOut 1 5 1 7)

def mmio : PolledOutput.Config := ⟨.mmio 10 11, 4⟩
def mmioPoll : Label := .vis (.mmioRead 1 3 11 1 4)
def mmioSend : Label := .vis (.mmioWrite 1 3 10 1 7)

-- The one-byte copy is visible to the sender at its own virtual base.
example : short.done = 1 ∧ short.fault = some 61 ∧ short.ram 60 = 7 ∧
    short.ram 61 = 61 := by decide +kernel

-- Controls: the exact synchronous captures succeed, in both PIO and MMIO.
example : PolledCopy.replay pio 1 0 sender short [pioPoll, pioSend] = some [2] ∧
    PolledCopy.replay mmio 1 3 sender short [mmioPoll, mmioSend] = some [4] := by
  decide +kernel

-- A wrong read width is rejected, independently of the write.
example : PolledCopy.replay pio 1 0 sender short
      [.vis (.portIn 1 6 2 2), pioSend] = none ∧
    PolledCopy.replay pio 1 0 sender short
      [.vis (.portIn 1 6 3 2), pioSend] = none ∧
    PolledCopy.replay mmio 1 3 sender short
      [.vis (.mmioRead 1 3 11 2 4), mmioSend] = none ∧
    PolledCopy.replay mmio 1 3 sender short
      [.vis (.mmioRead 1 3 11 4 4), mmioSend] = none := by decide +kernel

-- A wrong write width is rejected, independently of the poll.
example : PolledCopy.replay pio 1 0 sender short
      [pioPoll, .vis (.portOut 1 5 2 7)] = none ∧
    PolledCopy.replay pio 1 0 sender short
      [pioPoll, .vis (.portOut 1 5 4 7)] = none ∧
    PolledCopy.replay mmio 1 3 sender short
      [mmioPoll, .vis (.mmioWrite 1 3 10 2 7)] = none ∧
    PolledCopy.replay mmio 1 3 sender short
      [mmioPoll, .vis (.mmioWrite 1 3 10 4 7)] = none := by decide +kernel

-- A status value with high bits set and the same low byte still matches
-- acceptance by low byte, but the full value disagrees with the regenerated poll.
example : PolledCopy.replay pio 1 0 sender short
      [.vis (.portIn 1 6 1 0x102), pioSend] = none ∧
    PolledCopy.replay mmio 1 3 sender short
      [.vis (.mmioRead 1 3 11 1 0x104), mmioSend] = none := by decide +kernel

-- A data value with high bits set and the same low byte disagrees with the
-- echoed write value.
example : PolledCopy.replay pio 1 0 sender short
      [pioPoll, .vis (.portOut 1 5 1 0x107)] = none ∧
    PolledCopy.replay mmio 1 3 sender short
      [mmioPoll, .vis (.mmioWrite 1 3 10 1 0x107)] = none := by decide +kernel

-- The mismatches above are not due to an empty sender buffer or the copy.
-- A three-byte source with two permitted destinations completes two bytes.
def wide : UserCopy.Request :=
  ⟨{ window 7 with permit := fun v _ => v < 10 },
   { window 60 with permit := fun v _ => v < 62 }⟩

def pair : UserCopy.Result := UserCopy.run wide ram 3

example : pair.done = 2 ∧ pair.fault = some 62 ∧ pair.ram 60 = 7 ∧ pair.ram 61 = 8 := by
  decide +kernel

-- Two-byte captures accept both bytes at the right width and reject the
-- same events at another width or with a high bit in the data value.
example : PolledCopy.replay pio 1 0 sender pair
      [pioPoll, pioSend, pioPoll, .vis (.portOut 1 5 1 8)] = some [2, 2] ∧
    PolledCopy.replay mmio 1 3 sender pair
      [mmioPoll, mmioSend, mmioPoll, .vis (.mmioWrite 1 3 10 1 8)] = some [4, 4] := by
  decide +kernel

example : PolledCopy.replay pio 1 0 sender pair
      [pioPoll, pioSend, .vis (.portIn 1 6 1 0x102), .vis (.portOut 1 5 1 8)] = none ∧
    PolledCopy.replay pio 1 0 sender pair
      [pioPoll, pioSend, pioPoll, .vis (.portOut 1 5 2 8)] = none ∧
    PolledCopy.replay pio 1 0 sender pair
      [pioPoll, pioSend, pioPoll, .vis (.portOut 1 5 1 0x108)] = none ∧
    PolledCopy.replay mmio 1 3 sender pair
      [mmioPoll, .vis (.mmioWrite 1 3 10 2 7), mmioPoll, .vis (.mmioWrite 1 3 10 1 8)] = none ∧
    PolledCopy.replay mmio 1 3 sender pair
      [mmioPoll, .vis (.mmioWrite 1 3 10 1 0x107), mmioPoll, .vis (.mmioWrite 1 3 10 1 8)] = none := by
  decide +kernel

end PolledWidthTest
