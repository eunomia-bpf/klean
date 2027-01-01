import Solver.EndToEnd.LinkedBlock
import Solver.EndToEnd.LinkedWrites

/-! Register multiply, immediate rotate and multi-byte NOP in linked ranges.
Memory destinations of the rotate stay outside the write-free fragment. -/
open Solver.EndToEnd.LinkedBlock

-- imul %edx,%eax; imul $7,%rcx,%rax; rol $3,%eax; nopl 0(%rax,%rax,1); ret
example : check [[0x0f, 0xaf, 0xc2], [0x48, 0x6b, 0xc1, 0x07], [0xc1, 0xc0, 0x03],
    [0x0f, 0x1f, 0x44, 0x00, 0x00], [0xc3]] = true := by decide +kernel

-- imul (%rdi),%eax reads memory without writing it
example : check [[0x0f, 0xaf, 0x07], [0xc3]] = true := by decide +kernel

-- roll $3,(%rax) writes memory
example : check [[0xc1, 0x00, 0x03], [0xc3]] = false := by decide +kernel

-- one-operand mul is not admitted
example : check [[0xf7, 0xe2], [0xc3]] = false := by decide +kernel

-- A doubleword left shift supplies the sign bit for the overlapping word SAR.
-- CL = 32 masks to zero. CL = 33 selects one arithmetic right shift.
open Solver.EndToEnd.LinkedWrites in
#guard Id.run do
  let some xs := propose 0 [[0xd1, 0x26], [0x66, 0xd3, 0x3e], [0xc3]] | return false
  let run := fun cl =>
    let c : X86.Cpu := { regs := { rcx := cl }, mem := X86.Mem.empty.writeSize .d 0 0x4000 }
    let b := xs.foldl (fun a (op, n) => op.run n a) c
    (footprint xs c, b.mem.readSize .d 0)
  return run 32 == ([0, 1, 2, 3], 0x8000) && run 33 == ([0, 1, 2, 3, 0, 1], 0xc000)
