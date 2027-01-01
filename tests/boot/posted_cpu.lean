import Solver.EndToEnd.PostedCopy

namespace PostedCpuTest
open Solver.Core Solver.Machine Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8

def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- Valid translated payload: two copied bytes, 17 then 18.
def q : UserCopy.Request :=
  ⟨window 17, { window 40 with permit := fun v _ => v < 42 }⟩
def short := UserCopy.run q ram 3
def sender : UserCopy.Window := { window 140 with table := fun v => some (v.addr - 100) }
def ports : PolledOutput.Config := ⟨.pio 5 6, 2⟩

def poll (cpu : CpuId) (v : UInt64) : Label := .vis (.portIn cpu 6 1 v)
def send (cpu : CpuId) (b : UInt64) : Label := .vis (.portOut cpu 5 1 b)
def busy (cpu : CpuId) : Label := poll cpu 1
def ready (cpu : CpuId) : Label := poll cpu 2

-- Matched capture: every poll and output on CPU 1, completions placed
-- in the chunk after the first send and at the end of the second.
def matched : List Trace :=
  [[busy 1, ready 1], [send 1 17], [.tau], [ready 1, send 1 18], [.tau]]

-- Same completion placement, but the ready poll in the first chunk is
-- switched to CPU 2.
def readyFirstWrongCpu : List Trace :=
  [[busy 1, ready 2], [send 1 17], [.tau], [ready 1, send 1 18], [.tau]]

-- Same completion placement, but the ready poll in a later chunk is
-- switched to CPU 2.
def readyLaterWrongCpu : List Trace :=
  [[busy 1, ready 1], [send 1 17], [.tau], [ready 2, send 1 18], [.tau]]

-- Same completion placement, but the PIO output in a later chunk is
-- switched to CPU 2.
def sendLaterWrongCpu : List Trace :=
  [[busy 1, ready 1], [send 1 17], [.tau], [ready 1, send 2 18], [.tau]]

example : short.done = 2 ∧
    PostedCopy.check ports 1 0 sender short matched = some [] ∧
    PostedCopy.check ports 1 0 sender short readyFirstWrongCpu = none ∧
    PostedCopy.check ports 1 0 sender short readyLaterWrongCpu = none ∧
    PostedCopy.check ports 1 0 sender short sendLaterWrongCpu = none := by
  decide +kernel

end PostedCpuTest
