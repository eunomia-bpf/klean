import Solver.Machine.Device.PostedStream

namespace PostedMmioTrailingPollTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput
open Solver.Machine.PostedOutput.Stream

def cfg : Config := ⟨.mmio 10 11, 2⟩
def ready : Label := .vis (.mmioRead 1 3 11 1 2)
def busy : Label := .vis (.mmioRead 1 3 11 1 0)
def write (b : UInt64) : Label := .vis (.mmioWrite 1 3 10 1 b)
def final : Trace := [ready, write 31, .tau]
def capture : List Trace := [final, []]

-- Split immediately after the final silent completion, with an empty chunk
-- after it. The one-byte payload is fully posted.
example : checkChunks cfg 1 3 [31] capture = some [] := by decide +kernel

-- Appending a well-formed busy read on the same endpoint fails even though
-- the observed bytes are identical: no payload remains for it to poll for.
example : observe cfg 1 3 capture.flatten = [31] ∧
    observe cfg 1 3 (capture ++ [[busy]]).flatten = [31] ∧
    checkChunks cfg 1 3 [31] (capture ++ [[busy]]) = none := by decide +kernel

-- The same rejection holds without the trailing empty chunk.
example : checkChunks cfg 1 3 [31] [final, [busy]] = none := by decide +kernel

end PostedMmioTrailingPollTest
