import Solver.EndToEnd.PostedRetry

namespace PostedPioStatusPortTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8

def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- Two copied bytes, 17 and 18, at physical 40 and 41.
def q : UserCopy.Request := ⟨window 17, window 40⟩
def short := UserCopy.run q ram 2

-- The sender sees the copied bytes at the sender's base.
def sender : UserCopy.Window :=
  { window 140 with table := fun v => some (v.addr - 100) }

def ports : Config := ⟨.pio 5 6, 2⟩
def ready : Label := .vis (.portIn 1 6 1 2)
def sendByte (b : UInt64) : Label := .vis (.portOut 1 5 1 b)

-- First attempt completes byte 17. The second attempt is split after
-- its ready poll, before sending byte 18.
def capture : List (List Trace) :=
  [[[ready, sendByte 17, .tau]], [[ready], [sendByte 18, .tau]]]

-- Only the second status read changes, and only in its upper byte:
-- status port, CPU, width and low byte 2 stay. The completions and
-- both data writes are unchanged.
def raised : List (List Trace) :=
  [[[ready, sendByte 17, .tau]], [[.vis (.portIn 1 6 1 258)], [sendByte 18, .tau]]]

-- The original capture drains both bytes across its two attempts; the
-- second attempt alone consumes the suffix [18]. The mutated capture
-- fails at the altered status read.
example : short.done = 2 ∧ short.fault = none ∧
    PostedRetry.retry ports 1 0 [17, 18] capture = some [] ∧
    PostedRetry.retry ports 1 0 [18] [capture[1]] = some [] ∧
    PostedRetry.retry ports 1 0 [17, 18] raised = none ∧
    PostedRetry.retry ports 1 0 [18] [raised[1]] = none := by
  decide +kernel

-- The consumed bytes and per-attempt outputs do not distinguish the two.
example : observe ports 1 0 capture.flatten.flatten = [17, 18] ∧
    observe ports 1 0 raised.flatten.flatten = [17, 18] := by
  decide +kernel

-- A status value that keeps low byte 2 in higher bits is never a ready
-- poll for the second attempt, whether it arrives as a whole attempt
-- or split right after the status read.
example : PostedRetry.retry ports 1 0 [17, 18] capture.dropLast = some [18] ∧
    PostedRetry.retry ports 1 0 [17, 18]
      [[[ready, sendByte 17, .tau]], [[.vis (.portIn 1 6 1 514), sendByte 18, .tau]]] = none := by
  decide +kernel

end PostedPioStatusPortTest
