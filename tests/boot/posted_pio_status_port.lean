import Solver.EndToEnd.PostedRetry

namespace PostedPioStatusPortTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

-- A byte-wide PIO pair. Port 262 has the same low byte as the status
-- port 6, so only its upper byte distinguishes the two captures.
def ports : Config := ⟨.pio 5 6, 2⟩
def ready : Label := .vis (.portIn 1 6 1 2)
def shifted : Label := .vis (.portIn 1 262 1 2)
def sendByte (b : UInt64) : Label := .vis (.portOut 1 5 1 b)

-- Two attempts send two of the three payload bytes. The second attempt
-- starts at the status port, keeps the same CPU, width, value, data
-- port and completion, and moves only the status port's upper byte.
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
