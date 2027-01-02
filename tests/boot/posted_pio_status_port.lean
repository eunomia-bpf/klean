import Solver.EndToEnd.PostedSplit

namespace PostedPioStatusPortTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

-- A byte-wide PIO pair: data port 5, status port 6, mask 2. A status
-- sample is ready exactly when its low byte has bit 1 set, so the
-- sample 2 is ready. Port 262 keeps that low byte and moves only the
-- upper byte of the status port.
def ports : Config := ⟨.pio 5 6, 2⟩
def ready : Label := .vis (.portIn 1 6 1 2)
def shifted : Label := .vis (.portIn 1 262 1 2)
def sendByte (b : UInt64) : Label := .vis (.portOut 1 5 1 b)

-- Two attempts send the first two of three payload bytes. The second
-- attempt starts at the status port, with the same CPU, width, sample,
-- data port, value and completion as the original; only the status
-- port's upper byte changes.
def original : List (List Trace) :=
  [[[ready, sendByte 17, .tau]], [[ready], [sendByte 18, .tau]]]
def mutated : List (List Trace) :=
  [[[ready, sendByte 17, .tau]], [[shifted], [sendByte 18, .tau]]]

example : (262 : UInt64).toUInt8 = (6 : UInt64).toUInt8 ∧
    (262 : UInt64) / 256 = (6 : UInt64) / 256 + 1 ∧
    PostedRetry.retry ports 1 0 [17, 18, 19] original = some [19] ∧
    observe ports 1 0 original.flatten.flatten = [17, 18] ∧
    observe ports 1 0 mutated.flatten.flatten = [17, 18] ∧
    PostedRetry.retry ports 1 0 [17, 18, 19] mutated = none := by
  decide +kernel

end PostedPioStatusPortTest
