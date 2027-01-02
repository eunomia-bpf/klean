import Solver.EndToEnd.UserCopy

open Solver.Core Solver.Machine Solver.EndToEnd.UserCopy

-- Adjacent virtual bytes straddle a page boundary in both address spaces.
-- Neither physical pair is contiguous.
private def source : Window :=
  ⟨4095, fun v => if v.addr == 4095 then some 31 else if v.addr == 4096 then some 8 else none,
    fun _ => none, fun _ _ => true⟩

private def dest : Window :=
  ⟨8191, fun v => if v.addr == 8191 then some 91 else if v.addr == 8192 then some 42 else none,
    fun _ => none, fun _ _ => true⟩

private def initial : PhysicalMemory := fun p => p.toUInt8

private def observe (q : Request) (n : Nat) :=
  let r := run q initial n
  (r.done, r.fault, r.ram 91, r.ram 42, r.ram 8)

example : observe ⟨source, dest⟩ 0 = (0, none, 91, 42, 8) := by decide +kernel
example : observe ⟨source, dest⟩ 2 = (2, none, 31, 8, 8) := by decide +kernel
example : observe ⟨source, dest⟩ 4 = (2, some 4097, 31, 8, 8) := by decide +kernel

example : observe ⟨{ source with table := fun _ => none }, dest⟩ 2 =
    (0, some 4095, 91, 42, 8) := by decide +kernel
example : observe ⟨source, { dest with permit := fun _ pa => pa != 42 }⟩ 2 =
    (1, some 8192, 31, 42, 8) := by decide +kernel
-- Both sides deny the second byte: the source VA faults, the first byte
-- stays, and the mapped third byte is never reached.
private def source3 : Window :=
  { source with table := fun v => if v.addr == 4095 then some 31 else
      if v.addr == 4096 then some 8 else if v.addr == 4097 then some 33 else none }

private def dest3 : Window :=
  { dest with table := fun v => if v.addr == 8191 then some 91 else
      if v.addr == 8192 then some 42 else if v.addr == 8193 then some 99 else none }

private def bothDenied : Request :=
  ⟨{ source3 with permit := fun _ pa => pa != 8 },
    { dest3 with permit := fun _ pa => pa != 42 }⟩

example : (fun r => (r.done, r.fault, r.ram 91, r.ram 42, r.ram 99))
    (run bothDenied initial 3) = (1, some 4096, 31, 42, 99) := by decide +kernel
example : observe bothDenied 0 = (0, none, 91, 42, 8) := by decide +kernel

private def stale : Window :=
  { source with cache := fun v => if v.addr == 4096 then some 73 else none }

example : observe ⟨stale, dest⟩ 2 = (2, none, 31, 73, 8) := by decide +kernel
example : observe ⟨{ stale with permit := fun _ pa => pa != 73 }, dest⟩ 2 =
    (1, some 4096, 31, 42, 8) := by decide +kernel

-- Signed displacements use distinct bases. Reject mismatched keys and truncation.
private def row : List UInt8 := [240, 255, 255, 255, 8, 0, 0, 0, 5, 0, 0, 0]
example : lookup 32 16 5 row = some 44 := by decide +kernel
example : lookup 32 17 5 row = none := by decide +kernel
example : lookup 32 16 6 row = none := by decide +kernel
example : lookup 32 16 5 (row.take 11) = none := by decide +kernel
example : lookup 8 0 5 row = none := by decide +kernel
example : lookup 32 16 5 [240, 255, 255, 255, 216, 255, 255, 255, 5, 0, 0, 0] =
    none := by decide +kernel

-- Upper slot boundary: a target of 2^64-1 is reachable and 2^64 is not.
-- The record, PC and policy word are in range in both cases; only the
-- relative target displacement changes.
example : lookup 18446744073709551600 18446744073709551592 5
    [248, 255, 255, 255, 11, 0, 0, 0, 5, 0, 0, 0] =
    some 18446744073709551615 := by decide +kernel
example : lookup 18446744073709551600 18446744073709551592 5
    [248, 255, 255, 255, 12, 0, 0, 0, 5, 0, 0, 0] = none := by decide +kernel
