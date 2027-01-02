import Solver.EndToEnd.LinkedCounter

/-! Check the actual decoded instructions and the full invocation domain.
The observed word is at 128. The atomic destination comes from RDI. -/
open Solver.Binary Solver.EndToEnd LinkedCounter LinkedCounter.Fast X86

private def entry (n dst : Val) (expected : Val := 0) : LinkedCounter.Arch :=
  ⟨{ rip := 16, regs := { rsp := 4096, rdi := dst, rcx := 1, rax := expected },
     mem := Mem.empty.writeSize .q 128 n }, .kernel, fun _ => 0, fun _ => 0, 0, false, []⟩

private def pair (bytes : List UInt8) : Plan :=
  ⟨[], ⟨16, [0x65, 0x48, 0xff, 5, 104, 0, 0, 0]⟩, [⟨24, bytes⟩],
   ⟨28, [0x65, 0x48, 0xff, 13, 92, 0, 0, 0]⟩, ⟨36, [0x74, 1]⟩, [], ⟨38, [0xc3]⟩, []⟩

private def cas := pair [0xf0, 0x0f, 0xb1, 15]
private def add := pair [0xf0, 0x0f, 0xc1, 15]

-- A disjoint locked operation can take either compare-exchange arm.
example : domain cas 16 128 (entry 1 136) = true := by decide +kernel
example : domain cas 16 128 (entry 1 124 1) = true := by decide +kernel
example : domain add 16 128 (entry 0x8000000000000001 136) = true := by decide +kernel
example : domain cas 16 128 (entry 1 128) = false := by decide +kernel
example : domain add 16 128 (entry 1 125) = false := by decide +kernel
example : domain add 16 128 (entry 1 135) = false := by decide +kernel
-- A locked register operand and a source-dependent XADD address are unsupported.
example : (decode [0xf0, 0x0f, 0xb1, 0xc8]).isNone = true := by decide +kernel
example : (decode [0xf0, 0x0f, 0xc1, 9]).isNone = true := by decide +kernel
-- Even writing a single high flag bit is not a disjoint update.
example : domain (pair [0xf0, 0x80, 15, 128]) 16 128 (entry 1 135) = false := by decide +kernel
example : domain (pair [0xf0, 0x80, 15, 128]) 16 128 (entry 1 136) = true := by decide +kernel

-- Modular cancellation at wrap does not establish a natural ownership gain.
example : (select cas 128 (entry 0xffffffffffffffff 136)).isSome = true := by decide +kernel
example : domain cas 16 128 (entry 0xffffffffffffffff 136) = false := by decide +kernel
example : domain cas 16 128 (entry 0 136) = false := by decide +kernel

-- An unbalanced return, a decrement below the saved depth, and a callee
-- writing over the word must each fail for a different reason.
private def saved : Stack := [(0, 4104, 0)]
example : (Fast.run 128 0 [⟨16, [0xc3]⟩] (entry 1 128) saved 0).isSome = true := by decide +kernel
example : (Fast.run 128 0 [⟨16, [0xc3]⟩] (entry 1 128) saved 1).isNone = true := by decide +kernel
example : (Fast.run 128 0 [⟨16, [0x65, 0x48, 0xff, 13, 104, 0, 0, 0]⟩,
    ⟨24, [0xc3]⟩] (entry 1 128) saved 0).isNone = true := by decide +kernel
example : (Fast.run 128 0 [⟨16, [0x89, 15]⟩, ⟨18, [0xc3]⟩] (entry 1 128) saved 0).isNone = true := by decide +kernel
example : (Fast.run 128 0 [⟨16, [0x89, 15]⟩, ⟨18, [0xc3]⟩] (entry 1 136) saved 0).isSome = true := by decide +kernel

-- Independent arguments, a byte load and the overflow arm of NEG must
-- all agree with the actual code. A proposal cannot choose the successor.
private def guardedArgs : Plan :=
  { cas with front := [⟨2, [0x39, 0xf7]⟩, ⟨4, [0x74, 16]⟩,
    ⟨6, [0x80, 0x3a, 1]⟩, ⟨9, [0x75, 16]⟩,
    ⟨11, [0x66, 0xf7, 0xd9]⟩, ⟨14, [0x71, 16]⟩] }

private def args (second byte signed : Val) : LinkedCounter.Arch :=
  let x := entry 1 136
  { x with isa := { x.isa with
      rip := 2
      regs := { x.isa.regs with rsi := second, rdx := 160, rcx := signed },
      mem := x.isa.mem.writeSize .b 160 byte } }

example : domain guardedArgs 2 128 (args 0 1 0x8000) = true := by decide +kernel
example : domain guardedArgs 2 128 (args 136 1 0x8000) = false := by decide +kernel
example : domain guardedArgs 2 128 (args 0 0 0x8000) = false := by decide +kernel
example : domain guardedArgs 2 128 (args 0 1 0x7fff) = false := by decide +kernel

-- A frame-relative spill is subject to the same byte-separation proof.
private def spill : Plan :=
  { cas with body := [⟨24, [0x89, 0x45, 0xfc]⟩, ⟨27, [0x90]⟩] }

private def frameAt (base : Val) : LinkedCounter.Arch :=
  let x := entry 1 136
  { x with isa := { x.isa with regs := { x.isa.regs with rbp := base } } }

example : domain spill 16 128 (frameAt 140) = true := by decide +kernel
example : domain spill 16 128 (frameAt 139) = false := by decide +kernel
