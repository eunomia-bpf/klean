import Solver.Certificate.LinkedFrame

open Solver.Certificate.LinkedFrame X86

private def saved : Frame := (-8, [(.rbx, -8)])
private def localSlot : Frame := (-16, saved.2)

-- Clobber RBX while its original word is saved. Both successors of JZ
-- must restore it or leave a recoverable copy at the call destination.
private def fork (pop disp : UInt8) : Graph :=
  [(0, initial, [0x53]),
   (1, saved, [0x31, 0xdb]),
   (3, saved, [0x48, 0x83, 0xec, 8]),
   (7, localSlot, [0x89, 0x44, 0x24, disp]),
   (11, localSlot, [0x74, 6]),
   (13, localSlot, [0x48, 0x83, 0xc4, 8]),
   (17, saved, [pop]),
   (18, initial, [0xc3]),
   (19, localSlot, [0xe8, 1, 0, 0, 0])]

example : Verified 0 0 (fork 0x5b 4) 24 := verified (by decide +kernel)
#guard !check (fork 0x5d 4) 24 0 -- POP RBP in place of POP RBX
#guard !check (fork 0x5b 5) 24 0 -- one byte overlaps the save
#guard !check (fork 0x5b 4) 23 0 -- CALL also writes eight bytes
#guard !check ((fork 0x5b 4).dropLast) 24 0
#guard !check ((fork 0x5b 4).set 2 (3, initial, [0x48, 0x83, 0xec, 8])) 24 0
#guard !check [(0, initial, [0x31, 0xdb]), (2, initial, [0xc3])] 0 0
#guard !check [(0, initial, [0x53]), (1, saved, [0xc3])] 8 0
#guard !check [(0, initial, [0xff, 0xd0])] 8 0

-- Restoring in the wrong order or dropping a save with ADD is invalid.
private def pair : Frame := (-16, (.r12, -16) :: saved.2)
private def balanced : Graph :=
  [(0, initial, [0x53]), (1, saved, [0x41, 0x54]),
   (3, pair, [0x45, 0x31, 0xe4]), (6, pair, [0x41, 0x5c]),
   (8, saved, [0x5b]), (9, initial, [0xc3])]
example : Verified 0 0 balanced 16 := verified (by decide +kernel)
#guard !check (balanced.set 3 (6, pair, [0x5b])) 16 0
#guard !check [(0, initial, [0x53]), (1, saved, [0x48, 0x83, 0xc4, 8]),
  (5, initial, [0xc3])] 8 0
