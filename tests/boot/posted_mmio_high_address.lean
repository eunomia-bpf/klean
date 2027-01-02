import Solver.EndToEnd.PolledRoundtrip

namespace PostedMmioHighAddressTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8
def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- Destination denial leaves a stale fourth byte visible through the sender.
def q : UserCopy.Request :=
  ⟨window 21, { window 70 with permit := fun v _ => v < 73 }⟩
def short := UserCopy.run q ram 4
def sender := window 70

def cfg : Config := ⟨.mmio 13 14, 2⟩
def ready : Label := .vis (.mmioRead 1 3 14 1 2)
def sendByte (b : UInt64) : Label := .vis (.mmioWrite 1 3 13 1 b)
def sendByteHigh (b : UInt64) : Label :=
  .vis (.mmioWrite 1 3 (13 + 2 ^ 32) 1 b)
def attempt (b : UInt64) : List Trace := [[ready], [sendByte b], [.tau]]
def highAttempt (b : UInt64) : List Trace := [[ready], [sendByteHigh b], [.tau]]
def busy : Label := .vis (.mmioRead 1 3 14 1 0)
def attempts := [attempt 21, [[busy]], attempt 22]

-- The prefix and the original sequence replay, but the second write at
-- the high address aliases the data register only in the low 32 bits.
example : short.done = 3 ∧ short.fault = some 73 ∧
    PostedRetry.check cfg 1 3 sender short [attempt 21] = some [22, 23] ∧
    PostedRetry.check cfg 1 3 sender short attempts = some [23] ∧
    PostedRetry.check cfg 1 3 sender short
      [attempt 21, [[busy]], highAttempt 22] = none := by decide +kernel

-- Changing only the high address bits preserves the low bits, CPU,
-- device, width, payload, and completion of the second write.
example : (13 + 2 ^ 32 : UInt64).toUInt32 = (13 : UInt64).toUInt32 ∧
    (13 + 2 ^ 32 : UInt64) ≠ 13 ∧
    PostedRetry.check cfg 1 3 sender short
      (attempts ++ [attempt 23]) = some [] ∧
    PostedRetry.check cfg 1 3 sender short
      (attempts ++ [highAttempt 23]) = none := by decide +kernel

end PostedMmioHighAddressTest
