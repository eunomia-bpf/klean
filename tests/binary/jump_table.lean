import Solver.Binary.LinkedJumpTable

open Solver.Binary Solver.Binary.Artifact Solver.Binary.JumpTable Solver.Machine.Image

namespace Guarded

-- Three negative offsets, with a repeated destination. The MOVSXD
-- overwrites the index. The default is separate from all three slots.
private def body : Control.Body :=
  [[0x83, 0xf8, 2], [0x77, 18], [0x48, 0x8d, 0x0d, 20, 0, 0, 0],
   [0x48, 0x63, 0x04, 0x81], [0x48, 0x01, 0xc8], [0xff, 0xe0]]

private def other : Landing := (4119, [0xc3])
private def a : Landing := (4117, [0xc3])
private def b : Landing := (4118, [0x90])
private def entries := [a, b, a]

private def image (xs : Control.Body) (mid : Nat) : File :=
  let elf := 0x00010102464c457f + (3 <<< 128) + (62 <<< 144) + (1 <<< 160) +
    (4096 <<< 192) + (64 <<< 256) + (64 <<< 416) + (56 <<< 432) + (1 <<< 448)
  let ph := 1 + (5 <<< 32) + (120 <<< 64) + (4096 <<< 128) +
    (44 <<< 256) + (44 <<< 320) + (1 <<< 384)
  let code := (xs.flatten ++ [0xc3, 0x90, 0xc3]).foldr (fun (x : UInt8) n => x.toNat + 256 * n) 0
  let table := 0xfffffff5 + (mid <<< 32) + (0xfffffff5 <<< 64)
  ⟨164, .leaf (elf + (ph <<< 512) + (code <<< 960) + (table <<< 1216))⟩

private def file := image body 0xfffffff6
private def text : Mapping := ⟨120, 44, 4096, 44, false⟩
private def img : Image := ⟨4096, [text.segment file]⟩

private theorem parsed : parse file.bytes false = some img := by
  unfold img
  apply File.parsed (off := 64) (stride := 56) (count := 1)
  · decide +kernel
  · simp only [headers, header, File.le_eq, File.length] <;> rfl
  · simp only [Solver.Machine.Image.check, List.all_cons, List.all_nil, text, Mapping.segment, File.segment_size] <;> rfl

example : JumpTable.Linked file 4096 body other entries :=
  JumpTable.linked (text := text) (data := text) (exec := true) parsed
    (by decide +kernel) (.head _) (by decide +kernel) (.head _) (by decide +kernel)

example : accept file text text 4096 body other [a, a, b] = false := by decide +kernel
example : accept file text text 4096 body other [a, b] = false := by decide +kernel
example : accept file text text 4096 body a entries = false := by decide +kernel
example : accept file text text 4096 body other [a, (4118, [0xc3]), a] = false := by decide +kernel
example : accept (image body 0xfffffff5) text text 4096 body other entries = false := by decide +kernel
example : accept file text {text with write := true} 4096 body other entries = false := by decide +kernel
example : accept file text {text with len := 43} 4096 body other entries = false := by decide +kernel

-- Change both the bytes in the file and the proposed cuts so the check
-- must detect the altered data flow, not just a stale copy of the text.
private def altered (i : Nat) (bs : List UInt8) : Bool :=
  let xs := body.set i bs
  accept (image xs 0xfffffff6) text text 4096 xs other entries

example : altered 0 [0x83, 0xf9, 2] = false := by decide +kernel -- wrong index
example : altered 1 [0x73, 18] = false := by decide +kernel -- JAE
example : altered 3 [0x48, 0x63, 0x04, 0x41] = false := by decide +kernel -- scale two
example : altered 4 [0x48, 0x01, 0xd0] = false := by decide +kernel -- wrong base
example : altered 5 [0xff, 0xe1] = false := by decide +kernel -- wrong target
example : Control.accept 4096 21 body = false := by decide +kernel

-- With a nonzero upper half, CMP EAX sees zero while the SIB uses
-- 2^32. The short branch therefore cannot bound the table access.
private def plan := (recognize 4096 body).get (by decide +kernel)
private def input (index : X86.Val) := ({rip := 4096} : X86.Cpu).setReg .q .rax index

example : ¬plan.fits (input (2^32)) := by unfold Dispatch.fits; decide +kernel
example : X86.Cc.a.eval (plan.flags (input (2^32))) = false := by decide +kernel
example : plan.cost (input 2) = 6 ∧ plan.cost (input 3) = 2 := by decide +kernel
example : plan.target (input 3) = other.1.toUInt64.toBitVec := by decide +kernel

end Guarded
