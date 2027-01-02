import Solver.EndToEnd.PolledRoundtrip

namespace PostedRetryEmptyTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8
def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- The first source byte is denied, so nothing is copied. The destination
-- stays accessible, exposing its stale byte through the sender.
def q : UserCopy.Request :=
  ⟨{ window 21 with permit := fun _ _ => false }, window 70⟩
def short := UserCopy.run q ram 4
def sender := window 70

def cfg : Config := ⟨.mmio 13 14, 2⟩
def ready : Label := .vis (.mmioRead 1 3 14 1 2)
def sendByte (b : UInt64) : Label := .vis (.mmioWrite 1 3 13 1 b)
def attempt (b : UInt64) : List Trace := [[ready], [sendByte b], [.tau]]

example : short.done = 0 ∧ short.fault = some 21 ∧ short.ram 70 = 70 ∧
    sender.resolve 0 = some 70 ∧
    PostedRetry.check cfg 1 3 sender short [] = some [] ∧
    PostedRetry.check cfg 1 3 sender short [attempt 70] = none := by decide +kernel

end PostedRetryEmptyTest
