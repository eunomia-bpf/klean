import Solver.Binary.Save

open Solver.Binary Solver.Binary.Save Solver.Binary.Artifact
open Solver.Machine.Image Solver.Machine.Arch.X86 X86

-- A single register at a negative offset, followed by the caller's SP
-- and PC. The temporary and record base are independent of the layout.
private def code : Control.Body :=
  [[0x4c, 0x89, 0x4e, 0xf8], [0x48, 0x8d, 0x4c, 0x24, 8],
   [0x48, 0x89, 0x0e], [0x48, 0x8b, 0x0c, 0x24], [0x48, 0x89, 0x4e, 8],
   [0x31, 0xc0], [0xc3]]

private def spec : Layout := ⟨.rsi, .rcx, ⟨0, 3⟩, ⟨8, 4⟩, 5, 4, 2⟩
private def fields : Fields := [(.r9, ⟨-8, 4⟩)]

#guard (propose 4096 code).isSome
#guard (propose 4096 (code.drop 1)).isSome
#guard (propose 4096 (code.set 0 [0x4c, 0x89, 0x4e, 0xf7])).isSome
-- One byte of overlap, including across zero, and aliased slots.
#guard (propose 4096 (code.set 0 [0x4c, 0x89, 0x4e, 0xf9])).isNone
#guard (propose 4096 (code.set 4 [0x48, 0x89, 0x4e, 7])).isNone
#guard (propose 4096 (code.set 4 [0x48, 0x89, 0x4e, 0])).isNone
-- Different base, segment, stack delta, stack load, source, zeroing and return.
#guard (propose 4096 (code.set 0 [0x4c, 0x89, 0x4f, 0xf8])).isNone
#guard (propose 4096 (code.set 0 [0x64, 0x4c, 0x89, 0x4e, 0xf8])).isNone
#guard (propose 4096 (code.set 1 [0x48, 0x8d, 0x4c, 0x24, 4])).isNone
#guard (propose 4096 (code.set 3 [0x48, 0x8b, 0x4c, 0x24, 8])).isNone
#guard (propose 4096 (code.set 4 [0x48, 0x89, 0x56, 8])).isNone
#guard (propose 4096 (code.set 5 [0x31, 0xc9])).isNone
#guard (propose 4096 (code.take 6)).isNone
#guard (propose 4096 (code.take 5 ++ [[0x31, 0xc0, 0xc3]])).isNone
#guard (propose (2^64 - 22) code).isNone
example : ¬ Valid 4096 code spec [(.r8, ⟨-8, 4⟩)] := by decide +kernel
example : ¬ Valid 4096 code spec [(.r9, ⟨-9, 4⟩)] := by decide +kernel

private def entry (sp : Val) : State :=
  ⟨{ regs := { rsi := 8, rsp := sp } }, .user, fun _ => 0, fun _ => 0, 0, false, []⟩

-- Project just the addresses before kernel reduction of the concrete tests.
private theorem protected_iff (sp : Val) :
    Protected spec fields (entry sp) ↔
    Separate sp 0 ∧ Separate sp 8 ∧ Separate sp 16 := by
  change (∀ off ∈ ([-8, 0, 8] : List Val), Separate sp (8 + off)) ↔ _
  simp

-- The record is [0,24). A wrapping return slot can hit its first byte.
example : Protected spec fields (entry 24) := by rw [protected_iff]; decide +kernel
example : ¬ Protected spec fields (entry 23) := by rw [protected_iff]; decide +kernel
example : Protected spec fields (entry (-8)) := by rw [protected_iff]; decide +kernel
example : ¬ Protected spec fields (entry (-7)) := by rw [protected_iff]; decide +kernel

private def file : File :=
  let elf := 0x00010102464c457f + (3 <<< 128) + (62 <<< 144) + (1 <<< 160) +
    (4096 <<< 192) + (64 <<< 256) + (64 <<< 416) + (56 <<< 432) + (1 <<< 448)
  let ph := 1 + (5 <<< 32) + (120 <<< 64) + (4096 <<< 128) +
    (23 <<< 256) + (23 <<< 320) + (1 <<< 384)
  let bits := 0xc3c031084e8948240c8b480e894808244c8d48f84e894c
  ⟨143, .leaf (elf + (ph <<< 512) + (bits <<< 960))⟩

private def text : Mapping := ⟨120, 23, 4096, 23, false⟩
private def img : Image := ⟨4096, [text.segment file]⟩

private theorem parsed : parse file.bytes false = some img := by
  unfold img
  apply File.parsed (off := 64) (stride := 56) (count := 1)
  · decide +kernel
  · simp only [headers, header, File.le_eq, File.length] <;> rfl
  · simp only [check, List.all_cons, List.all_nil, text, Mapping.segment, File.segment_size]
    decide +kernel

example : Save.Linked file 4096 code spec fields :=
  Save.linked (r := text) parsed (by decide +kernel) (.head _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
