import Solver.EndToEnd.PostedRetry

namespace PostedMmioBoundaryTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd
open Solver.Machine.PostedOutput.Stream

def cfg : Config := ⟨.mmio 13 14, 2⟩

def ready : Label := .vis (.mmioRead 1 3 14 1 2)
def write (b : UInt64) : Label := .vis (.mmioWrite 1 3 13 1 b)

-- One byte: ready poll, posted write, and its completion.
def byte (b : UInt64) : Trace := [ready, write b, .tau]

-- Chunks of one stream: the poll and posted write, then the completion
-- followed by the rest of the capture.
def head (b : UInt64) : Trace := [ready, write b]
def completion : Trace := [.tau]
def tail (b : UInt64) : Trace := completion ++ byte b

def labels (as : List (List Trace)) : Trace := as.flatten.flatten

-- Two identical data bytes, with a chunk boundary just before the pending
-- completion inside one attempt.
def within : List (List Trace) := [[head 21, tail 21]]
example : labels within = byte 21 ++ byte 21 ∧
    observe cfg 1 3 (labels within) = [21, 21] ∧
    PostedRetry.retry cfg 1 3 [21, 21] within = some [] := by
  decide +kernel

-- The same flattened capture when the boundary starts another attempt:
-- the first attempt ends with its posted write still pending.
def split : List (List Trace) := [[head 21], [tail 21]]
example : labels split = labels within ∧
    PostedRetry.retry cfg 1 3 [21, 21] split = none := by
  decide +kernel

-- An attempt ending right after the ready poll, before the posted write,
-- also rejects the split.
def pollOnly : List (List Trace) :=
  [[[ready]], [[write 21, .tau, ready, write 21, .tau]]]
example : labels pollOnly = labels within ∧
    PostedRetry.retry cfg 1 3 [21, 21] pollOnly = none := by
  decide +kernel

-- An attempt boundary right after each completion accepts the same capture.
def joined : List (List Trace) := [[byte 21], [byte 21]]
example : labels joined = labels within ∧
    PostedRetry.retry cfg 1 3 [21, 21] joined = some [] := by
  decide +kernel

-- The exact remainder of every valid capture, including a payload byte
-- left after the two identical bytes.
example : PostedRetry.retry cfg 1 3 [21, 21, 22] within = some [22] ∧
    PostedRetry.retry cfg 1 3 [21, 21, 22] joined = some [22] ∧
    PostedRetry.retry cfg 1 3 [21, 21] [[byte 21]] = some [21] ∧
    PostedRetry.retry cfg 1 3 [21, 21] [[head 21]] = none ∧
    PostedRetry.retry cfg 1 3 [21, 21] [[byte 21, completion]] = none ∧
    PostedRetry.retry cfg 1 3 [21, 21] [[byte 21], [completion]] = none := by
  decide +kernel

end PostedMmioBoundaryTest
