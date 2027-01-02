import Solver.EndToEnd.PolledRoundtrip

namespace PostedPioHighBitsTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8

def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- Two copied bytes, 17 and 18, at physical 40 and 41.
def q : UserCopy.Request := ⟨window 17, window 40⟩
def short := UserCopy.run q ram 2

def sender : UserCopy.Window :=
  { window 140 with table := fun v => some (v.addr - 100) }

def ports : Config := ⟨.pio 5 6, 2⟩
def ready : Label := .vis (.portIn 1 6 1 2)
def sendByte (b : UInt64) : Label := .vis (.portOut 1 5 1 b)

-- A completed first byte, then a second attempt split after its ready poll.
def capture : List (List Trace) :=
  [[[ready, sendByte 17, .tau]], [[ready], [sendByte 18, .tau]]]

-- Bit 8 alone keeps the low byte 18, and only the second attempt's
-- write label changes.
def widened : List (List Trace) :=
  [[[ready, sendByte 17, .tau]], [[ready], [sendByte 274, .tau]]]

-- Bits 9 and above are rejected the same way.
def higher : List (List Trace) :=
  [[[ready, sendByte 17, .tau]], [[ready], [sendByte 530, .tau]]]

example : short.done = 2 ∧ short.fault = none ∧
    PostedRetry.check ports 1 0 sender short capture = some [] ∧
    observe ports 1 0 capture.flatten.flatten = [17, 18] ∧
    PostedRetry.check ports 1 0 sender short widened = none ∧
    observe ports 1 0 widened.flatten.flatten = [17, 18] ∧
    PostedRetry.check ports 1 0 sender short higher = none := by
  decide +kernel

end PostedPioHighBitsTest
