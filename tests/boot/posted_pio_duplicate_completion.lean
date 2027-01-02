import Solver.EndToEnd.PolledRoundtrip

namespace PostedPioDuplicateCompletionTest
open Solver.Core Solver.Machine Solver.EndToEnd Solver.Machine.PolledOutput
open Solver.Machine.PostedOutput.Stream

def ports : Config := ⟨.pio 7 8, 1⟩
def ready : Label := .vis (.portIn 1 8 1 1)
def sent (b : UInt64) : Label := .vis (.portOut 1 7 1 b)

-- Two valid transfers: a ready poll, a posted write, and its completion.
def first : Trace := [ready, sent 31, .tau]
def second : Trace := [ready, sent 32, .tau]
def chunks : List Trace := [first, second]

-- Splitting immediately after the first completion drains both bytes.
-- Repeating that completion at the start of the second chunk must fail,
-- even though the observed requests in both captures are still [31, 32].
example : checkChunks ports 1 0 [31, 32] chunks = some [] ∧
    observe ports 1 0 ([first, second].flatten) = [31, 32] ∧
    observe ports 1 0 ([first, .tau :: second].flatten) = [31, 32] ∧
    checkChunks ports 1 0 [31, 32] [first, .tau :: second] = none := by
  decide +kernel

end PostedPioDuplicateCompletionTest
