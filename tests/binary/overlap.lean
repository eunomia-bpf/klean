import Solver.Binary

open Solver.Binary Solver.Binary.Artifact Solver.Binary.Transfer.Overlap
open Solver.Machine.Image Solver.Machine.Arch.X86 X86

private def code : Chunks :=
  [[0x48, 0x89, 0xf8], [0x48, 0x29, 0xf0], [0x48, 0x39, 0xd0],
   [0x0f, 0x83, 0xbd, 0xff, 0xff, 0xff], [0x48, 0x89, 0xd1],
   [0x48, 0x8d, 0x7c, 0x17, 0xff], [0x48, 0x8d, 0x74, 0x16, 0xff],
   [0xfd], [0xf3, 0xa4], [0xfc], [0x48, 0x8d, 0x47, 1], [0xc3]]

-- A signed near displacement and a short branch with a different target.
#guard ((propose 4096 code).map (·.target 4096)) == some 4044
#guard ((propose 4096 (code.set 3 [0x73, 0x23])).map (·.target 4096)) == some 4142
#guard (propose 4096 (code.set 8 [0xf3, 0x40, 0xa4])).isSome

-- Reversed subtraction, strict comparison, swapped index, wrong last
-- byte, wrong return value, changed REP width, missing RET and bad spans.
#guard (propose 4096 (code.set 1 [0x48, 0x29, 0xc6])).isNone
#guard (propose 4096 (code.set 3 [0x77, 0x23])).isNone
#guard (propose 4096 (code.set 5 [0x48, 0x8d, 0x7c, 0x0f, 0xff])).isNone
#guard (propose 4096 (code.set 6 [0x48, 0x8d, 0x74, 0x16, 0xfe])).isNone
#guard (propose 4096 (code.set 10 [0x48, 0x8d, 0x47, 2])).isNone
#guard (propose 4096 (code.set 8 [0xf3, 0xa5])).isNone
#guard (propose 4096 (code.take 11)).isNone
#guard (propose (2^64 - 36) code).isNone
#guard (propose 4096 (code ++ [[0xc3]])).isNone

-- An executable segment containing the complete sequence.
private def file : File :=
  let elf := 0x00010102464c457f + (3 <<< 128) + (62 <<< 144) + (1 <<< 160) +
    (4096 <<< 192) + (64 <<< 256) + (64 <<< 416) + (56 <<< 432) + (1 <<< 448)
  let ph := 1 + (5 <<< 32) + (120 <<< 64) + (4096 <<< 128) +
    (37 <<< 256) + (37 <<< 320) + (1 <<< 384)
  let bits := 0xc301478d48fca4f3fdff16748d48ff177c8d48d18948ffffffbd830fd03948f02948f88948
  ⟨157, .leaf (elf + (ph <<< 512) + (bits <<< 960))⟩

private def text : Mapping := ⟨120, 37, 4096, 37, false⟩
private def img : Image := ⟨4096, [text.segment file]⟩

private theorem parsed : parse file.bytes false = some img := by
  unfold img
  apply File.parsed (off := 64) (stride := 56) (count := 1)
  · decide +kernel
  · simp only [headers, header, File.le_eq, File.length] <;> rfl
  · simp only [check, List.all_cons, List.all_nil, text, Mapping.segment, File.segment_size]
    decide +kernel

example : Transfer.Overlap.Linked file 4096 ⟨-67, 6, 2⟩ code :=
  Transfer.Overlap.linked (r := text) parsed (by decide +kernel) (.head _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Direction changes at the exclusive end and never selects an empty copy.
example : Descend 5 5 1 := by unfold Descend; decide +kernel
example : ¬ Descend 5 5 0 := by unfold Descend; decide +kernel
example : ¬ Descend 7 5 2 := by unfold Descend; decide +kernel
example : ¬ ((0 - (-4 : Val)).toNat < 4) := by decide +kernel

private def entry (sp : Val) : State :=
  ⟨{ regs := { rdi := 16, rsi := 15, rdx := 2, rsp := sp } },
    .user, fun _ => 0, fun _ => 0, 0, false, []⟩

-- Check only the eight addresses in the stack slot.
private theorem protected_iff (a : State) :
    Protected a ↔ (Mem.span .q (a.isa.regs.get .rsp)).all (fun q =>
      decide (q.toNat < (dst a).toNat ∨ (dst a).toNat + count a ≤ q.toNat)) = true := by
  simp [Protected, List.all_eq_true]

-- The destination may start right after the slot. Moving the slot by
-- one byte then puts its high byte inside the destination.
example : Protected (entry 8) := by rw [protected_iff]; decide +kernel
example : ¬ Protected (entry 9) := by rw [protected_iff]; decide +kernel
example : ¬ Protected (entry 17) := by rw [protected_iff]; decide +kernel
example : Protected (entry 18) := by rw [protected_iff]; decide +kernel
