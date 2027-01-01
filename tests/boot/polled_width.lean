import Solver.EndToEnd.PolledCopy

namespace PolledWidthTest
open Solver.Core Solver.Machine Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8

def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- One-byte source: the destination mapping stops after byte 0.
def q : UserCopy.Request :=
  ⟨{ window 7 with permit := fun v _ => v < 9 }, window 60⟩
def stopDst : UserCopy.Window := { window 60 with permit := fun v _ => v == 60 }
def stopRun : UserCopy.Result := UserCopy.run ⟨q.src, stopDst⟩ ram 2
def sender : UserCopy.Window := { window 160 with table := fun v => some (v.addr - 100) }

-- PIO controls (byte widths, low-byte values).
def ports : PolledOutput.Config := ⟨.pio 5 6, 2⟩
def ready : Label := .vis (.portIn 1 6 1 2)
def send (v : UInt64) : Label := .vis (.portOut 1 5 1 v)

example : stopRun.done = 1 ∧ stopRun.ram 60 = 7 ∧
    PolledCopy.replay ports 1 0 sender stopRun [ready, send 7] = some [2] := by
  decide +kernel

-- Change only the status-read width, or only the data-write width.
example : PolledCopy.replay ports 1 0 sender stopRun
      [.vis (.portIn 1 6 2 2), send 7] = none ∧
    PolledCopy.replay ports 1 0 sender stopRun
      [ready, .vis (.portOut 1 5 2 7)] = none ∧
    PolledCopy.replay ports 1 0 sender stopRun
      [.vis (.portIn 1 6 2 2), .vis (.portOut 1 5 2 7)] = none := by
  decide +kernel

-- Oversized values whose low bytes still match the control.
example : PolledCopy.replay ports 1 0 sender stopRun
      [.vis (.portIn 1 6 1 258), send 7] = none ∧
    PolledCopy.replay ports 1 0 sender stopRun
      [ready, .vis (.portOut 1 5 1 263)] = none ∧
    PolledCopy.replay ports 1 0 sender stopRun
      [.vis (.portIn 1 6 1 258), .vis (.portOut 1 5 1 263)] = none := by
  decide +kernel

-- MMIO controls (byte widths, low-byte values).
def mapped : PolledOutput.Config := ⟨.mmio 10 11, 4⟩
def mmioReady : Label := .vis (.mmioRead 1 3 11 1 4)
def mmioBusy : Label := .vis (.mmioRead 1 3 11 1 0)
def mmioSend (v : UInt64) : Label := .vis (.mmioWrite 1 3 10 1 v)

example : PolledCopy.replay mapped 1 3 sender stopRun
      [mmioReady, mmioSend 7] = some [4] ∧
    PolledCopy.replay mapped 1 3 sender stopRun
      [mmioBusy, mmioReady, mmioSend 7] = some [0, 4] := by
  decide +kernel

-- Change only the status-read width, or only the data-write width.
example : PolledCopy.replay mapped 1 3 sender stopRun
      [.vis (.mmioRead 1 3 11 2 4), mmioSend 7] = none ∧
    PolledCopy.replay mapped 1 3 sender stopRun
      [mmioReady, .vis (.mmioWrite 1 3 10 2 7)] = none ∧
    PolledCopy.replay mapped 1 3 sender stopRun
      [.vis (.mmioRead 1 3 11 2 4), .vis (.mmioWrite 1 3 10 2 7)] = none := by
  decide +kernel

-- Oversized values whose low bytes still match the control.
example : PolledCopy.replay mapped 1 3 sender stopRun
      [.vis (.mmioRead 1 3 11 1 260), mmioSend 7] = none ∧
    PolledCopy.replay mapped 1 3 sender stopRun
      [mmioReady, .vis (.mmioWrite 1 3 10 1 263)] = none ∧
    PolledCopy.replay mapped 1 3 sender stopRun
      [.vis (.mmioRead 1 3 11 1 260), .vis (.mmioWrite 1 3 10 1 263)] = none := by
  decide +kernel

-- Destination faults leave the next byte untouched.
example : stopRun.fault = some 61 ∧ stopRun.ram 61 = 61 := by decide +kernel

-- Wider accesses also fail when the other event is an exact match.
example : PolledCopy.replay ports 1 0 sender stopRun
      [.vis (.portIn 1 6 3 2), send 7] = none ∧
    PolledCopy.replay ports 1 0 sender stopRun
      [.vis (.portIn 1 6 4 2), send 7] = none ∧
    PolledCopy.replay ports 1 0 sender stopRun
      [ready, .vis (.portOut 1 5 4 7)] = none ∧
    PolledCopy.replay mapped 1 3 sender stopRun
      [.vis (.mmioRead 1 3 11 4 4), mmioSend 7] = none ∧
    PolledCopy.replay mapped 1 3 sender stopRun
      [mmioReady, .vis (.mmioWrite 1 3 10 4 7)] = none := by decide +kernel

-- A three-byte source with two permitted destinations completes two bytes.
def wide : UserCopy.Request :=
  ⟨{ window 7 with permit := fun v _ => v < 10 },
   { window 60 with permit := fun v _ => v < 62 }⟩

def pair : UserCopy.Result := UserCopy.run wide ram 3

example : pair.done = 2 ∧ pair.fault = some 62 ∧ pair.ram 60 = 7 ∧ pair.ram 61 = 8 := by
  decide +kernel

-- Two-byte captures accept both bytes at the right width and reject the
-- same events at another width or with a high bit in the data value.
example : PolledCopy.replay ports 1 0 sender pair
      [ready, send 7, ready, .vis (.portOut 1 5 1 8)] = some [2, 2] ∧
    PolledCopy.replay mapped 1 3 sender pair
      [mmioReady, mmioSend 7, mmioReady, .vis (.mmioWrite 1 3 10 1 8)] = some [4, 4] := by
  decide +kernel

example : PolledCopy.replay ports 1 0 sender pair
      [ready, send 7, .vis (.portIn 1 6 1 0x102), .vis (.portOut 1 5 1 8)] = none ∧
    PolledCopy.replay ports 1 0 sender pair
      [ready, send 7, ready, .vis (.portOut 1 5 2 8)] = none ∧
    PolledCopy.replay ports 1 0 sender pair
      [ready, send 7, ready, .vis (.portOut 1 5 1 0x108)] = none ∧
    PolledCopy.replay mapped 1 3 sender pair
      [mmioReady, .vis (.mmioWrite 1 3 10 2 7), mmioReady, .vis (.mmioWrite 1 3 10 1 8)] = none ∧
    PolledCopy.replay mapped 1 3 sender pair
      [mmioReady, .vis (.mmioWrite 1 3 10 1 0x107), mmioReady, .vis (.mmioWrite 1 3 10 1 8)] = none := by
  decide +kernel

end PolledWidthTest
