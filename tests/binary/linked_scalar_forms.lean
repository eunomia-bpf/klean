import Solver.Certificate.LinkedBlock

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

-- 16-bit two- and three-operand forms, register and memory sources.
example : check [[0x66, 0x0f, 0xaf, 0xc7], [0xc3]] = true := by decide +kernel
example : check [[0x66, 0x69, 0xc7, 1, 0], [0xc3]] = true := by decide +kernel
example : check [[0x66, 0x6b, 0xc7, 1], [0xc3]] = true := by decide +kernel
example : check [[0x66, 0x0f, 0xaf, 0x07], [0xc3]] = true := by decide +kernel

-- The operand-size prefix stays rejected for other 16-bit forms.
example : check [[0x66, 0x89, 0xc0], [0xc3]] = false := by decide +kernel
example : check [[0x66, 0xc1, 0xc0, 8], [0xc3]] = false := by decide +kernel
