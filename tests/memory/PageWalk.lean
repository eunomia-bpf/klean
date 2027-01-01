import Solver.Machine.PageWalk

/-! Concrete tables at 0x1000..0x4000 mapping virtual page zero to 0x5000. -/
open Solver.Core Solver.Machine Solver.Machine.PageWalk

/-- Each table's first entry is present, writable and user accessible. The
second byte holds the next frame's address bits. -/
def tables (leaf : UInt8) : PhysicalMemory := fun a =>
  if a = 0x1000 then 7 else if a = 0x1001 then 0x20
  else if a = 0x2000 then 7 else if a = 0x2001 then 0x30
  else if a = 0x3000 then 7 else if a = 0x3001 then 0x40
  else if a = 0x4000 then leaf else if a = 0x4001 then 0x50
  else 0

def flags : Control := ⟨true, true, true, true, false⟩

def at' (va : UInt64) : CpuVA := ⟨va⟩

example : table flags (tables 7) 0x1000 true .write (at' 0x123) = some 0x5123 := by decide
example : table flags (tables 5) 0x1000 true .read (at' 0x123) = some 0x5123 := by decide
example : table flags (tables 5) 0x1000 true .write (at' 0x123) = none := by decide
example : table flags (tables 5) 0x1000 false .write (at' 0x123) = none := by decide
-- SMAP and SMEP keep the supervisor off a user page.
example : table flags (tables 7) 0x1000 false .read (at' 0x123) = none := by decide
example : table flags (tables 7) 0x1000 false .fetch (at' 0x123) = none := by decide
example : table flags (tables 3) 0x1000 false .fetch (at' 0x123) = some 0x5123 := by decide
example : table flags (tables 3) 0x1000 true .read (at' 0x123) = none := by decide
example : table flags (tables 6) 0x1000 false .read (at' 0x123) = none := by decide
-- A large leaf at the root and a noncanonical address fault.
example : decode true 3 0x87 = .fault := by decide
example : decode true 1 0x200087 = .leaf 0x200000 := by decide
example : decode true 1 0x202087 = .fault := by decide
example : table flags (tables 7) 0x1000 true .read (at' 0x800000000000) = none := by decide
