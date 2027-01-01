import Solver.EndToEnd.PostedBudgetPair

namespace PostedPairCpuTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd.PostedBudget

private def cfg : Config := ⟨.pio 40 41, 8⟩
-- First batch is a busy poll followed by a ready poll; the second batch
-- adds one ready poll. Each budget therefore drains only two of three bytes.
private def left : List (List UInt8) := [[0, 8], [8]]
private def right : List (List UInt8) := [[8, 0], [8]]
private def a := (attempts cfg 1 2 [11, 12, 13] left).flatten.flatten
private def b := (attempts cfg 2 3 [21, 22, 23] right).flatten.flatten

-- Each CPU observes only its own posted bytes, in either serial order.
-- The observer device id is irrelevant for PIO, so swapping it (2 ↔ 3)
-- changes nothing; a third CPU observes nothing at all.
example :
    observe cfg 1 2 (a ++ b) = [11, 12] ∧ observe cfg 1 2 (b ++ a) = [11, 12] ∧
    observe cfg 2 3 (a ++ b) = [21, 22] ∧ observe cfg 2 3 (b ++ a) = [21, 22] ∧
    observe cfg 1 3 (a ++ b) = [11, 12] ∧ observe cfg 1 3 (b ++ a) = [11, 12] ∧
    observe cfg 2 2 (a ++ b) = [21, 22] ∧ observe cfg 2 2 (b ++ a) = [21, 22] ∧
    observe cfg 3 2 (a ++ b) = [] ∧ observe cfg 3 3 (b ++ a) = [] := by
  decide +kernel

end PostedPairCpuTest
