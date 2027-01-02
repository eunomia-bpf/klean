import Solver.Certificate.LinkedBlock

/-! Word-sized, byte shift, rotate, bit count and byte increment forms in the
linked write-exclusion fragment. Bytes are from the assembler. -/
open Solver.EndToEnd.LinkedBlock Solver.Isa.Jit

def bytes (xs : List Nat) : Bytes := xs.map (BitVec.ofNat 8)

def registerForms : List (List Nat) := [
  [0x66, 0x89, 0xc1],             -- mov %ax,%cx
  [0x66, 0x81, 0xc2, 0x34, 0x12], -- add $0x1234,%dx
  [0x66, 0x83, 0xf8, 0x05],       -- cmp $5,%ax
  [0x66, 0xf3, 0x0f, 0xb8, 0xc8], -- popcnt %ax,%cx
  [0xf3, 0x48, 0x0f, 0xb8, 0xc8], -- popcnt %rax,%rcx
  [0xf3, 0x48, 0x0f, 0xbd, 0x17], -- lzcnt (%rdi),%rdx
  [0xf3, 0x44, 0x0f, 0xbc, 0xcf], -- tzcnt %edi,%r9d
  [0xc0, 0xc0, 0x03],             -- rol $3,%al
  [0xd2, 0xca],                   -- ror %cl,%dl
  [0xd2, 0xea],                   -- shr %cl,%dl
  [0x40, 0xd0, 0xe7],             -- shl $1,%dil
  [0x48, 0xd1, 0xc0],             -- rol $1,%rax
  [0xd3, 0xc8],                   -- ror %cl,%eax
  [0x41, 0xfe, 0xc0],             -- inc %r8b
  [0xfe, 0xc8]]                   -- dec %al

/-- Each form is accepted, and the block continues to the return. -/
example : registerForms.all (fun x => check [bytes x, bytes [0xc3]]) = true := by
  decide +kernel

def rejected : List (List Nat) := [
  [0x66, 0x89, 0x07],             -- mov %ax,(%rdi)
  [0xfe, 0x07],                   -- incb (%rdi)
  [0xd0, 0x07],                   -- rolb $1,(%rdi)
  [0xfe, 0xd0],                   -- reserved FE extension
  [0xc0, 0xf0, 0x01],             -- reserved shift extension
  [0xfe, 0xc4],                   -- inc %ah
  [0x66, 0x50],                   -- push %ax
  [0x66, 0xc3],                   -- word-sized return
  [0x66, 0x0f, 0xbc, 0xc8],       -- bsf %ax,%cx
  [0xf3, 0x0f, 0xaf, 0xc1],       -- repeat prefix on IMUL
  [0x66, 0xf3, 0x48, 0x0f, 0xb8, 0xc8]]

example : rejected.all (fun x => (decode (bytes x)).isNone) = true := by decide +kernel
