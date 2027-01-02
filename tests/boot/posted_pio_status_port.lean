import Solver.EndToEnd.PolledRoundtrip

namespace PostedPioStatusPortTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

-- PIO status port 6, data port 5, ready mask 2.
def ports : Config := ⟨.pio 5 6, 2⟩
def ready (v : UInt64) : Label := .vis (.portIn 1 6 1 v)
def sendByte (b : UInt64) : Label := .vis (.portOut 1 5 1 b)
def attempt (v b : UInt64) : List Trace := [[ready v], [sendByte b], [.tau]]

-- First attempt: status 2 (ready) writes and completes one byte.
-- Second attempt: same ready bit, status value raised by 256.
def first : List Trace := attempt 2 17
def second : List Trace := attempt 2 18
def secondModified : List Trace := attempt 258 18

-- The original two-attempt capture replays, consuming both bytes;
-- the first attempt alone leaves the second byte pending.
example : PostedRetry.retry ports 1 0 [17, 18] [first] = some [18] ∧
    PostedRetry.retry ports 1 0 [17, 18] [first, second] = some [] := by
  decide +kernel

-- Raising only the upper byte of the second status value preserves the
-- ready bit (258 &&& 2 ≠ 0), the CPU, the data port, the width and the
-- completions, but changes the captured label, so the modified second
-- attempt fails — whether it arrives as one chunk or split across chunk
-- boundaries.
example : PostedRetry.retry ports 1 0 [17, 18] [first, secondModified] = none ∧
    PostedRetry.retry ports 1 0 [17, 18]
      [first, [[ready 258]], [[sendByte 18], [.tau]]] = none ∧
    PostedRetry.retry ports 1 0 [17, 18]
      [first, [[ready 258], [sendByte 18]], [[.tau]]] = none := by
  decide +kernel

end PostedPioStatusPortTest
