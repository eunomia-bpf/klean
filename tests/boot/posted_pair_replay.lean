import Solver.EndToEnd.PostedPairReplay

namespace PostedPairReplayTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd.PostedBudget

private def cfg : Config := ⟨.mmio 40 41, 8⟩
private def left : Trace :=
  [.vis (.mmioRead 1 2 41 1 0), .vis (.mmioRead 1 2 41 1 9),
   .vis (.mmioWrite 1 2 40 1 11), .tau]
private def right : Trace :=
  [.vis (.mmioRead 1 3 41 1 8), .vis (.mmioWrite 1 3 40 1 21), .tau]
private def check := replayPair cfg 1 1 2 3 [11, 12] [21]

-- The first device runs short. The second finishes with one poll.
example : check (left ++ right) = some ([0, 9], [8]) ∧
    check (right ++ left) = some ([0, 9], [8]) := by
  decide +kernel

-- Both visible projections still replay after moving the first completion
-- past the next read, or interleaving a whole transfer after a busy poll.
example : check (left.take 3 ++ right.take 1 ++ [.tau] ++ right.drop 1) = none ∧
    check (left.take 1 ++ right ++ left.drop 1) = none ∧
    check (left ++ right ++ [.tau]) = none := by
  decide +kernel

-- A wrong data byte keeps the order and completion positions intact.
example : check (left ++ [.vis (.mmioRead 1 3 41 1 8),
    .vis (.mmioWrite 1 3 40 1 22), .tau]) = none := by
  decide +kernel

private def ports : Config := ⟨.pio 40 41, 8⟩
private def burst (i : CpuId) (x : UInt64) : Trace :=
  [.vis (.portIn i 41 1 8), .vis (.portOut i 40 1 x), .tau]

-- The port number alone cannot separate two senders on the same CPU.
example : replayPair ports 1 2 2 3 [11] [21] (burst 2 21 ++ burst 1 11) = some ([8], [8]) ∧
    replayPair ports 1 1 2 3 [11] [21] (burst 1 11 ++ burst 1 21) = none ∧
    replayPair ports 1 2 2 2 [11] [21] (burst 1 11 ++ burst 2 21) = none ∧
    replayPair ports 1 2 2 3 [] [21] (burst 2 21) = some ([], [8]) := by
  decide +kernel

end PostedPairReplayTest
