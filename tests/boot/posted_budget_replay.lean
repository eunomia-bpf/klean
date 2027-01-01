import Solver.EndToEnd.PostedBudgetReplay

namespace PostedBudgetReplayTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd
open Solver.EndToEnd.PostedBudget

def mapped : Config := ⟨.mmio 17 18, 4⟩
def readStatus (v : UInt64) : Label := .vis (.mmioRead 2 3 18 1 v)
def sendByte (v : UInt64) : Label := .vis (.mmioWrite 2 3 17 1 v)

-- The first attempt is empty. The second spans several chunks,
-- and the last attempt reads a busy status without sending another byte.
def capture : List (List Trace) :=
  [[], [[readStatus 2, readStatus 5], [], [sendByte 41], [.tau]], [[readStatus 8]]]

example : recovered capture = [[], [2, 5], [8]] ∧
    (recovered capture).flatten.countP mapped.ready = 1 ∧
    observe mapped 2 3 capture.flatten.flatten = [41] := by decide +kernel

example : PostedRetry.retry mapped 2 3 [41, 42] capture = some [42] := by
  apply (retry_iff _ _ _ _ _ _).mpr
  decide +kernel

-- End the first attempt at the ready poll. Both the concatenated
-- labels and the total ready count survive, but one retry now ends pending.
def pending : List (List Trace) :=
  [[[readStatus 2, readStatus 5]], [[sendByte 41, .tau]], [[readStatus 8]]]

example : pending.flatten.flatten = capture.flatten.flatten ∧
    (recovered pending).flatten = (recovered capture).flatten ∧
    attempts mapped 2 3 [41, 42] (recovered pending) ≠
      pending.map (fun chunks => [chunks.flatten]) ∧
    PostedRetry.retry mapped 2 3 [41, 42] pending = none := by decide +kernel

def ports : Config := ⟨.pio 7 8, 1⟩
def offered : List (List UInt8) := [[2], [3, 1], [1]]
def runs := attempts ports 1 0 [31] offered

-- Unused polls disappear after the first write, but the final empty
-- attempt remains. Regenerating from the smaller budget is exact.
example : recovered runs = [[2], [3], []] ∧
    offered.flatten.countP ports.ready = 3 ∧
    (recovered runs).flatten.countP ports.ready = 1 ∧
    attempts ports 1 0 [31] (recovered runs) = runs := by decide +kernel

def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩
def sender := window 80
def q : UserCopy.Request := ⟨window 31, { sender with permit := fun v _ => v < 81 }⟩
def short := UserCopy.run q (fun a => a.toUInt8) 2

-- The one recovered ready poll accounts for all copied bytes. Even with
-- an empty remainder, the second requested byte was never copied.
example : short.fault = some 81 ∧ short.done = 1 ∧
    (observe ports 1 0 runs.flatten.flatten).length = (recovered runs).flatten.countP ports.ready ∧
    PostedRetry.check ports 1 0 sender short runs = some [] := by
  have ok : PostedRetry.check ports 1 0 sender short runs = some [] := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, recovered_count ports 1 0 ok, ok⟩

end PostedBudgetReplayTest
