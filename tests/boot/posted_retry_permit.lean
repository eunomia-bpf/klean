import Solver.EndToEnd.PolledRoundtrip

namespace PostedRetryPermitTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8

def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- Short copy: 17 and 18 reach physical 40 and 41, the third destination
-- byte 42 is denied, so two bytes are copied and the copy stops there.
def q : UserCopy.Request :=
  ⟨window 17, { window 40 with permit := fun v _ => v < 42 }⟩
def short := UserCopy.run q ram 3

-- The sender sees the copied bytes through a translated window: base + j
-- at virtual 140 + j resolves to physical 40 + j. The translation is
-- fixed; only the sender's access policy differs between the cases.
def sender : UserCopy.Window :=
  { window 140 with table := fun v => some (v.addr - 100) }
def allowBelow (limit : Nat) : UserCopy.Window :=
  { sender with permit := fun _ pa => pa.toNat < limit }

def cfg : Config := ⟨.pio 5 6, 2⟩
def ready : Label := .vis (.portIn 1 6 1 2)
def busy : Label := .vis (.portIn 1 6 1 1)
def sendByte (b : UInt64) : Label := .vis (.portOut 1 5 1 b)
def attempt (b : UInt64) : List Trace := [[ready], [sendByte b], [.tau]]

-- Completed first byte, a busy attempt, then the second byte.
def capture : List (List Trace) := [attempt 17, [[busy]], attempt 18]

-- Completed first byte and a busy attempt; the suffix 18 is still pending.
def half : List (List Trace) := [attempt 17, [[busy]]]

example : short.done = 2 ∧ short.fault = some 42 ∧
    -- Both access policies at or above the copied prefix accept the same capture.
    PostedRetry.check cfg 1 0 sender short capture = some [] ∧
    PostedRetry.check cfg 1 0 (allowBelow 42) short capture = some [] ∧
    PostedRetry.check cfg 1 0 (allowBelow 42) short half = some [18] ∧
    -- Allowing only the first byte denies the second, copied but unsent byte.
    PostedRetry.check cfg 1 0 (allowBelow 41) short capture = none ∧
    PostedRetry.check cfg 1 0 (allowBelow 41) short half = none := by
  decide +kernel

end PostedRetryPermitTest
