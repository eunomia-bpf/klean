import Solver.EndToEnd.TranslatedBlock

namespace TranslatedBufferCheck
open Solver.Core Solver.Machine Solver.EndToEnd.TranslatedPort

/-- Page walk: byte 0 at `0x1000` lives at `0x5000`, byte 1 at `0x1001`
lives at `0x6000`. No other address is mapped. -/
def pages : PageTable := fun v =>
  if v.addr = 0x1000 then some 0x5000
  else if v.addr = 0x1001 then some 0x6000
  else none

/-- Distinct byte at each candidate physical address, so a stale hit is
observable in the returned bytes rather than only in the address used. -/
def memory : PhysicalMemory := fun a =>
  if a = 0x5000 then 0xaa
  else if a = 0x6000 then 0xbb
  else if a = 0x7000 then 0xcc
  else 0

/-- Denies the stale target `0x7000` while permitting both walk targets. -/
def allow (_ : VirtAddr) (pa : PhysAddr) : Bool := pa ≠ 0x7000

/-- Cold cache: every byte is resolved by the page walk. -/
def cold : Tlb := fun _ => none

/-- Stale entry for the second byte only: `0x1001` is cached as `0x7000`,
differing from the walk target `0x6000`. The first byte is uncached. -/
def stale : Tlb := fun v => if v.addr = 0x1001 then some 0x7000 else none

-- Without the stale hit, both bytes come from the page walk.
#guard buffer pages allow memory cold 0x1000 2 == some [0xaa, 0xbb]

-- With the stale hit, the second byte is the cached physical byte `0xcc`,
-- not the walk byte `0xbb` (checked under a permissive policy, since
-- `allow` denies the stale target).
#guard buffer pages (fun _ _ => true) memory stale 0x1000 2 == some [0xaa, 0xcc]
#guard buffer pages (fun _ _ => true) memory stale 0x1000 2 !=
  buffer pages (fun _ _ => true) memory cold 0x1000 2

-- The cached physical byte is denied by `allow`, so the full read fails
-- even though the walk target `0x6000` for that byte would be permitted.
#guard buffer pages (fun _ _ => true) memory stale 0x1000 2 == some [0xaa, 0xcc]
#guard buffer pages allow memory stale 0x1000 2 == none

-- The successful shorter read stops before the stale byte.
#guard buffer pages allow memory stale 0x1000 1 == some [0xaa]
#guard buffer pages allow memory stale 0x1000 0 == some []

-- Invalidating the stale entry restores the walk result.
#guard buffer pages allow memory (MMU.invlpg stale ⟨0x1001⟩) 0x1000 2 == some [0xaa, 0xbb]

example : buffer pages allow memory stale 0x1000 2 = none := by decide
example : buffer pages allow memory stale 0x1000 1 = some [0xaa] := by decide
example : buffer pages allow memory cold 0x1000 2 = some [0xaa, 0xbb] := by decide

end TranslatedBufferCheck
