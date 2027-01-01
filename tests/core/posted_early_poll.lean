import Solver.Machine.Device.PostedReplay

namespace PostedEarlyPollTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput

def ports : Config := ⟨.pio 9 10, 4⟩
def busy : Label := .vis (.portIn 2 10 1 1)
def ready : Label := .vis (.portIn 2 10 1 5)
def sent (b : UInt64) : Label := .vis (.portOut 2 9 1 b)

-- Canonical flat capture: two transferred bytes separated by an intervening
-- busy poll, with each posted completion directly after its write.
-- All three samples are recovered.
example : PostedOutput.replay ports 2 3 [255, 7]
    [ready, sent 255, .tau, busy, ready, sent 7, .tau] = some [5, 1, 5] ∧
    PostedOutput.replay ports 2 3 [255, 7]
      (schedule ports 2 3 true (trace ports 2 3 [5, 1, 5] [255, 7])) = some [5, 1, 5] := by
  decide +kernel

-- Moving only the busy poll ahead of the first silent completion keeps
-- every visible event and the total length, but breaks completion order:
-- the write must complete before the next poll. Replay rejects it.
example : PostedOutput.replay ports 2 3 [255, 7]
      [ready, sent 255, busy, .tau, ready, sent 7, .tau] = none := by
  decide +kernel

end PostedEarlyPollTest
