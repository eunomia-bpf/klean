import Solver.Certificate.LinkedFrame

open Solver.Certificate LinkedStack

private def restored (g : Graph) (peak : Nat) : Bool :=
  LinkedFrame.check g peak 0 (LinkedFrame.plan g (LinkedFrame.propose g 0))

-- MOVSD, ADDSD, CVTTSD2SI. Only the last instruction writes a GPR.
private def convert (modrm : UInt8) : Graph :=
  [((0, initial), [0xf2, 0x0f, 0x10, 7]),
   ((4, initial), [0xf2, 0x0f, 0x58, 0xc1]),
   ((8, initial), [0xf2, 0x48, 0x0f, 0x2c, modrm]),
   ((13, initial), [0xc3])]

example : LinkedFrame.Verified 0 0 (convert 0xc0) 0 :=
  LinkedFrame.verified (fun _ => []) (by decide +kernel) (by decide +kernel)

#guard !check (convert 0xe0) 0 false 0  -- RSP
#guard check (convert 0xd8) 0 false 0 && !restored (convert 0xd8) 0  -- RBX
#guard !check ((convert 0xc0).take 3) 0 false 0

-- The caller saves RBX. A packed store below the callee's RSP must
-- protect both the inner continuation and the caller's saved register.
private def packed (disp : UInt8) : Graph :=
  let save : X86.Val := 0 - 8
  let slot := save - 8
  [((0, initial), [0x53]),
   ((1, save, []), [0xe8, 2, 0, 0, 0]),
   ((6, save, []), [0x5b]),
   ((7, initial), [0xc3]),
   ((8, slot, [(slot, 6)]), [0x0f, 0x29, 0x44, 0x24, disp]),
   ((13, slot, [(slot, 6)]), [0xc3])]

example : LinkedFrame.Verified 0 0 (packed 0xf0) 32 :=
  LinkedFrame.verified (LinkedFrame.plan (packed 0xf0)
    [[], [(3, 2^64-8)], [(3, 2^64-8)], [], [(3, 2^64-8)], [(3, 2^64-8)]])
    (by decide +kernel) (by decide +kernel)
#guard !check (packed 0xf0) 31 false 0
#guard !check (packed 0xf1) 32 false 0

-- A 16-byte spill ending one byte inside saved RBX loses restoration
-- even though the caller's return address remains intact.
private def saved (disp : UInt8) : Graph :=
  [((0, initial), [0x53]),
   ((1, 0 - 8, []), [0x0f, 0x11, 0x44, 0x24, disp]),
   ((6, 0 - 8, []), [0x5b]),
   ((7, initial), [0xc3])]
#guard check (saved 0xf0) 24 false 0 && restored (saved 0xf0) 24
#guard check (saved 0xf1) 24 false 0 && !restored (saved 0xf1) 24

private def spill (bytes : List UInt8) : Graph :=
  [((0, initial), bytes), ((bytes.length, initial), [0xc3])]
#guard check (spill [0xf3, 0x0f, 0x11, 0x44, 0x24, 0xfc]) 4 false 0
#guard !check (spill [0xf2, 0x0f, 0x11, 0x44, 0x24, 0xfc]) 8 false 0
#guard check (spill [0x66, 0x0f, 0xd6, 0x44, 0x24, 0xf8]) 8 false 0
#guard !check (spill [0x0f, 0x11, 0x44, 0x44, 0xf0]) 16 false 0  -- indexed
#guard !check (spill [0x0f, 0x11, 0x47, 0xf0]) 16 false 0      -- RDI

-- Run through the actual fetch port. MOVAPS faults at an unaligned RSP.
-- MOVUPS at the same address advances to the RET.
private def runStore (opcode : UInt8) (rsp : X86.Val) : Bool :=
  let bytes := [0x0f, opcode, 0x44, 0x24, 0xf0]
  let g := spill bytes
  let a := ({} : X86.Cpu).setReg .q .rsp rsp
  let s : State := ⟨fun _ => ⟨a, some initial, (), ()⟩,
    fun j => (bytes ++ [0xc3])[j.toNat]?.getD 0, (), fun _ => (), (), (), ()⟩
  (issue g s).any fun t =>
    let fault := opcode == 0x29 && rsp == 1
    context t == some initial && (cpu t).stopped == fault &&
      (cpu t).rip == (if fault then 0 else 5) && (issue g t).isNone == fault

#guard runStore 0x29 1
#guard runStore 0x29 0
#guard runStore 0x11 1
