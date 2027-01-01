import Solver.EndToEnd.PostedRetry

namespace PostedPioStatusPortTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8

def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- Two copied bytes, 17 and 18, at physical 40 and 41.
def q : UserCopy.Request := ⟨window 17, window 40⟩
def short := UserCopy.run q ram 2

def sender : UserCopy.Window :=
  { window 140 with table := fun v => some (v.addr - 100) }

-- PIO data port 5, status port 6, ready mask 2.
def ports : Config := ⟨.pio 5 6, 2⟩
def ready (p : UInt16) : Label := .vis (.portIn 1 p 1 2)
def sendByte (b : UInt64) : Label := .vis (.portOut 1 5 1 b)

-- Each attempt polls the status port, writes one byte and completes it.
def first : List Trace := [[ready 6], [sendByte 17], [.tau]]
def second : List Trace := [[ready 6], [sendByte 18], [.tau]]

-- Status port raised by 256: low byte stays 6, CPU, width and value
-- stay the same, and the data port and completion stay 5 and .tau.
def moved : List Trace := [[ready 262], [sendByte 18], [.tau]]

-- The capture is well formed and consumes the whole payload over two
-- attempts; the first attempt alone leaves the second byte unsent.
example : short.done = 2 ∧ short.fault = none ∧
    PostedRetry.retry ports 1 0 [17, 18] [first] = some [18] ∧
    PostedRetry.retry ports 1 0 [17, 18] [first, second] = some [] := by
  decide +kernel

-- Changing only the status port's high byte keeps the sampled low byte
-- (2 is ready) but changes the poll label, so the retry rejects it,
-- whether it is the whole second attempt or split across chunks.
example : sample (ready 262) = some 2 ∧
    sample (ready 6) = some 2 ∧
    PostedRetry.retry ports 1 0 [17, 18] [first, moved] = none ∧
    PostedRetry.retry ports 1 0 [17, 18]
      [first, [[ready 262]], [[sendByte 18], [.tau]]] = none ∧
    PostedRetry.retry ports 1 0 [17, 18]
      [first, [[ready 262], [sendByte 18]], [[.tau]]] = none := by
  decide +kernel

end PostedPioStatusPortTest
