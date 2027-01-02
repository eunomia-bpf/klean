import Solver.EndToEnd.PolledRoundtrip

namespace PostedBudgetMaskTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

-- Ready means bit 1 (mask 2) is set. Values 1 and 4 are nonzero but
-- lack that bit, so they are busy. Values 3 and 6 are ready even
-- though they carry other bits as well.
def cfg : Config := ⟨.mmio 13 14, 2⟩
def pollByte (v : UInt64) : Label := .vis (.mmioRead 1 3 14 1 v)
def writeByte (v : UInt64) : Label := .vis (.mmioWrite 1 3 13 1 v)

def payload : List UInt8 := [21, 22, 23]
def polls : List (List UInt8) := [[1, 4], [3], [1], [6, 1]]
def runs := PostedBudget.attempts cfg 1 3 payload polls

-- The first batch polls twice, sends nothing, and leaves every byte
-- pending. The second batch's ready sample (3) sends only 21. The
-- third batch is busy again. The fourth batch sends 22 on its ready
-- sample (6) and leaves 23 pending after its busy sample (1).
example : runs = [[[pollByte 1, pollByte 4]], [[pollByte 3, writeByte 21, .tau]],
      [[pollByte 1]], [[pollByte 6, writeByte 22, .tau, pollByte 1]]] ∧
    PostedBudget.attempts cfg 1 3 payload (polls.take 1) =
      [[[pollByte 1, pollByte 4]]] ∧
    PostedRetry.retry cfg 1 3 payload (runs.take 1) = some payload ∧
    PostedRetry.retry cfg 1 3 payload (runs.take 2) = some [22, 23] ∧
    PostedRetry.retry cfg 1 3 payload (runs.take 3) = some [22, 23] ∧
    PostedRetry.retry cfg 1 3 payload runs = some [23] ∧
    observe cfg 1 3 runs.flatten.flatten = [21, 22] := by decide +kernel

-- A write inserted right after a busy sample is not a completion of
-- the schedule: the batch is rejected outright, and so is the whole
-- run built on it. The same write after a ready sample is accepted.
example : PostedRetry.retry cfg 1 3 payload [[[pollByte 1, writeByte 21, .tau]]] = none ∧
    PostedRetry.retry cfg 1 3 payload [[[pollByte 4, writeByte 21, .tau]]] = none ∧
    PostedRetry.retry cfg 1 3 payload
      (PostedBudget.attempts cfg 1 3 payload [[1, 4]] ++
        [[[pollByte 1, writeByte 21, .tau]]]) = none ∧
    PostedRetry.retry cfg 1 3 payload [[[pollByte 3, writeByte 21, .tau]]] = some [22, 23] :=
  by decide +kernel

end PostedBudgetMaskTest
