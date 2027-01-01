import Solver.Certificate.LinkedFrame

open Solver.Certificate LinkedStack

private def slot : X86.Val := 0 - 8

-- The second PUSH saves an already-clobbered R12. The entry value
-- must remain in the first slot until the outer POP.
private def nested (last : UInt8) : Graph :=
  [((0, initial), [0x41, 0x54]),
   ((2, slot, []), [0x45, 0x31, 0xe4]),
   ((5, slot, []), [0x41, 0x54]),
   ((7, slot - 8, []), [0x41, 0x5c]),
   ((9, slot, []), [0x41, last]),
   ((11, initial), [0xc3])]

private def checked (g : Graph) (peak : Nat) : Bool :=
  LinkedFrame.check g peak 0 (LinkedFrame.plan g (LinkedFrame.propose g 0))

private def saved : LinkedFrame.Saves := [(12, slot.toNat)]
private def hints := [[], saved, saved, saved, saved, []]

example : LinkedFrame.Verified 0 0 (nested 0x5c) 16 :=
  LinkedFrame.verified (LinkedFrame.plan (nested 0x5c) hints)
    (by decide +kernel) (by decide +kernel)

#guard checked (nested 0x5c) 16
#guard !LinkedFrame.check (nested 0x5c) 16 0 (LinkedFrame.plan (nested 0x5c) (hints.set 3 []))
#guard check (nested 0x5d) 16 false 0
#guard !checked (nested 0x5d) 16

-- A one-byte overlap with the saved RBX stays inside the memory window.
private def spillByte (disp : UInt8) : Graph :=
  [((0, initial), [0x53]),
   ((1, slot, []), [0x88, 0x44, 0x24, disp]),
   ((5, slot, []), [0x5b]),
   ((6, initial), [0xc3])]

#guard check (spillByte 0xff) 9 false 0 && checked (spillByte 0xff) 9
#guard check (spillByte 7) 9 false 0 && !checked (spillByte 7) 9

-- A partial register write on just the fallthrough path also matters.
private def branch (reg : UInt8) : Graph :=
  [((0, initial), [0x75, 2]), ((2, initial), [reg, 1]), ((4, initial), [0xc3])]

#guard check (branch 0xb0) 0 false 0 && checked (branch 0xb0) 0
#guard check (branch 0xb3) 0 false 0 && !checked (branch 0xb3) 0
