import Solver.Certificate.LinkedImage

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

private def forwardCode : Chunks :=
  [[0x48, 0x89, 0xf8], [0x48, 0x83, 0xfa, 8], [0x72, 20],
   [0xf7, 0xc7, 7, 0, 0, 0], [0x74, 12], [0xa4], [0x48, 0xff, 0xca],
   [0xf7, 0xc7, 7, 0, 0, 0], [0x75, 0xf4], [0x48, 0x89, 0xd1], [0x48, 0xc1, 0xe9, 3],
   [0xf3, 0x48, 0xa5], [0x83, 0xe2, 7], [0x74, 5], [0xa4], [0xff, 0xca], [0x75, 0xfb], [0xc3]]

section
open Transfer.Forward

-- Lengths come from the proposed slices. A near JNE changes both branches.
#guard (Transfer.Forward.propose 4044 forwardCode).isSome
#guard ((Transfer.Forward.propose 4044 (forwardCode.set 11 [0xf3, 0x66, 0x48, 0xa5])).map
  (·.repLen)) == some 4
#guard (Transfer.Forward.propose 4044 ((forwardCode.set 13 [0x74, 9]).set 16
  [0x0f, 0x85, 0xf7, 0xff, 0xff, 0xff])).isSome
#guard (Transfer.Forward.propose 4044 (forwardCode.set 11 [0xf3, 0x48, 0xab])).isNone
#guard (Transfer.Forward.propose 4044 (forwardCode.set 2 [0x72, 19])).isNone
#guard (Transfer.Forward.propose 4044 (forwardCode.set 8 [0x75, 0xf5])).isNone
#guard (Transfer.Forward.propose 4044 (forwardCode.set 10 [0x48, 0xc1, 0xe9, 2])).isNone
#guard (Transfer.Forward.propose 4044 (forwardCode.set 12 [0x83, 0xe2, 3])).isNone
#guard (Transfer.Forward.propose 4044 (forwardCode.set 13 [0x74, 6])).isNone
#guard (Transfer.Forward.propose 4044 (forwardCode.set 16 [0x75, 0xfc])).isNone
#guard (Transfer.Forward.propose 4044 (forwardCode.take 17)).isNone
#guard (Transfer.Forward.propose (2^47 - 29) forwardCode).isNone
#guard (Transfer.Forward.propose (2^64 - 49) forwardCode).isNone

-- Short, aligned and unaligned lengths, including the longest prologue.
#guard lead 1 7 == 0 && lead 1 8 == 7 && lead 8 8 == 0
#guard cost 1 0 == 9 && cost 8 8 == 12 && cost 1 8 == 42
end

-- One executable segment with the two entry points separated by padding.
private def file : File :=
  let elf := 0x00010102464c457f + (3 <<< 128) + (62 <<< 144) + (1 <<< 160) +
    (4096 <<< 192) + (64 <<< 256) + (64 <<< 416) + (56 <<< 432) + (1 <<< 448)
  let ph := 1 + (5 <<< 32) + (120 <<< 64) + (4044 <<< 128) +
    (89 <<< 256) + (89 <<< 320) + (1 <<< 384)
  let copy := 0xc3fb75caffa4057407e283a548f303e9c148d18948f47500000007c7f7caff48a40c7400000007c7f7147208fa8348f88948
  let bits := 0xc301478d48fca4f3fdff16748d48ff177c8d48d18948ffffffbd830fd03948f02948f88948
  ⟨209, .leaf (elf + (ph <<< 512) + (copy <<< 960) + (bits <<< 1376))⟩

private def text : Mapping := ⟨120, 89, 4044, 89, false⟩
private def img : Image := ⟨4096, [text.segment file]⟩

private theorem parsed : parse file.bytes false = some img := by
  unfold img
  apply File.parsed (off := 64) (stride := 56) (count := 1)
  · decide +kernel
  · simp only [headers, header, File.le_eq, File.length] <;> rfl
  · simp only [check, List.all_cons, List.all_nil, text, Mapping.segment, File.segment_size]
    decide +kernel

private theorem dispatch : Transfer.Overlap.Linked file 4096 ⟨-67, 6, 2⟩ code :=
  Transfer.Overlap.linked (r := text) parsed (by decide +kernel) (.head _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem copied : Transfer.Forward.LinkedCopy file 4044 ⟨3, 2⟩ forwardCode :=
  Transfer.Forward.linkedCopy (r := text) parsed (by decide +kernel) (.head _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : Transfer.Move.Linked file 4096 code 4044 forwardCode :=
  Transfer.Move.linked dispatch copied (by decide +kernel) (by decide +kernel)

-- Both windows move by the same bias. A link-time target cannot stand
-- in for the actual branch destination at the rebased instruction pointer.
example : Solver.Certificate.LinkedCopy.Verified 4044 4096 forwardCode none :=
  Solver.Certificate.LinkedCopy.forward ⟨3, 2⟩ (by decide +kernel) (by decide +kernel)

example : Solver.Certificate.LinkedCopy.Verified 4096 4096 code (some (8140, forwardCode)) :=
  Solver.Certificate.LinkedCopy.move ⟨-67, 6, 2⟩ ⟨3, 2⟩ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : Layout.target ⟨-67, 6, 2⟩ 8192 ≠ 4044 := by decide +kernel

-- Altering the declared shift also breaks the independent file binding.
example : file.slice 120 50 ≠ (forwardCode.set 10 [0x48, 0xc1, 0xe9, 2]).flatten := by decide +kernel

-- A changed displacement still decodes as a dispatch but misses the copy entry.
#guard ((propose 4096 (code.set 3 [0x0f, 0x83, 0xbe, 0xff, 0xff, 0xff])).map
  (·.target 4096)) == some 4045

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
