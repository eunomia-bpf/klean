import Solver.EndToEnd.PolledRoundtrip

namespace PostedMmioRetryStatusTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

-- MMIO status register 14, data register 13, ready mask 2.
def cfg : Config := ⟨.mmio 13 14, 2⟩
def ready (v : UInt64) : Label := .vis (.mmioRead 1 3 14 1 v)
def sendByte (b : UInt64) : Label := .vis (.mmioWrite 1 3 13 1 b)
def attempt (v b : UInt64) : List Trace := [[ready v], [sendByte b], [.tau]]

-- First attempt: status 2 (ready) writes and completes one byte.
-- Second attempt: same ready bit, status value raised by 256.
def first : List Trace := attempt 2 21
def second : List Trace := attempt 2 22
def secondModified : List Trace := attempt 258 22

-- The original two-attempt capture replays, consuming both bytes;
-- the first attempt alone leaves the second byte pending.
example : PostedRetry.retry cfg 1 3 [21, 22] [first] = some [22] ∧
    PostedRetry.retry cfg 1 3 [21, 22] [first, second] = some [] := by
  decide +kernel

-- Raising only the byte-wide status value by 256 preserves the ready
-- bit (258 &&& 2 ≠ 0) but changes the captured label, so the modified
-- second attempt fails — whether it arrives as one chunk or split
-- across chunk boundaries.
example : PostedRetry.retry cfg 1 3 [21, 22] [first, secondModified] = none ∧
    PostedRetry.retry cfg 1 3 [21, 22]
      [first, [[ready 258]], [[sendByte 22], [.tau]]] = none ∧
    PostedRetry.retry cfg 1 3 [21, 22]
      [first, [[ready 258], [sendByte 22]], [[.tau]]] = none := by
  decide +kernel

end PostedMmioRetryStatusTest
