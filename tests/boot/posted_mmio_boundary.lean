import Solver.EndToEnd.PolledRoundtrip

namespace PostedMmioBoundaryTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

def cfg : Config := ⟨.mmio 13 14, 2⟩
def ready : Label := .vis (.mmioRead 1 3 14 1 2)
def sendByte (b : UInt64) : Label := .vis (.mmioWrite 1 3 13 1 b)
def full (b : UInt64) : List Trace := [[ready], [sendByte b], [.tau]]
-- Chunk boundary before the pending MMIO completion, within one attempt.
def splitBeforeCompletion (b : UInt64) : List Trace := [[ready, sendByte b], [.tau]]

-- A chunk split before a pending completion is still one attempt: the
-- completion in the next chunk drains it, leaving the second identical
-- byte unsent.
example : PostedRetry.retry cfg 1 3 [21, 21] [splitBeforeCompletion 21] = some [21] := by
  decide +kernel

-- The same flattened capture, with the boundary promoted to an attempt
-- boundary, is rejected: the first attempt ends awaiting a completion.
example : PostedRetry.retry cfg 1 3 [21, 21] [[[ready, sendByte 21]], [[.tau]]] = none := by
  decide +kernel

-- An attempt boundary after the completion is accepted, and the second
-- attempt consumes the second identical byte, leaving no remainder.
example : PostedRetry.retry cfg 1 3 [21, 21] [full 21, full 21] = some [] := by
  decide +kernel

-- The same split is also accepted when the attempt boundary follows the
-- completed first attempt and the second attempt is itself split before
-- its pending completion.
example : PostedRetry.retry cfg 1 3 [21, 21] [full 21, splitBeforeCompletion 21] = some [] := by
  decide +kernel

end PostedMmioBoundaryTest
