import Solver.Binary.Restore

open Solver.Binary Solver.Binary.Restore Solver.Machine.Arch.X86 X86

-- Normalize EDX into ECX, load R10 at R8-8, then jump through R8+16.
private def setup : Control.Body := [[0x31, 0xc9], [0x83, 0xfa, 1], [0x11, 0xd1]]
private def loads : Control.Body := [[0x4d, 0x8b, 0x50, 0xf8], [0x41, 0xff, 0x60, 16]]
private def record : Record := ⟨.r8, [⟨.r10, -8, 4⟩], 16, 4⟩
private def plan : Plan := ⟨record, some ⟨.rcx, .rdx, 2, 3, 2⟩⟩

example : recognize 32 (setup ++ loads) = some plan := by decide +kernel
example : recognize 32 loads = some ⟨record, none⟩ := by decide +kernel
example : nonzero 0x100000000 = 1 := by decide +kernel
example : nonzero 0x7fffffffffffffff = 0xffffffff := by decide +kernel

private def initial (target : Val) : State :=
  let m := (Mem.empty.writeSize .q 24 0x1234).writeSize .q 48 target
  ⟨{ rip := 32, regs := { r8 := 32, rdx := 0x100000000 }, mem := m },
    .user, fun _ => 0, fun _ => 0, 0, false, []⟩

-- The last instruction checks the loaded target. Earlier loads survive a halt.
example : ∃ z, Path (chain 32 plan.ops) 0 (initial 0x3050) (List.replicate 5 .tau) z ∧
    z.isa.regs.get .rcx = 1 ∧ z.isa.regs.get .r10 = 0x1234 ∧ z.isa.rip = 0x3050 ∧
    z.isa.stopped = false := by
  obtain ⟨z, path, res⟩ := execute plan 0 (initial 0x3050) (List.Subset.refl _) rfl (by decide +kernel)
  exact ⟨z, path, res.frame .rcx (by simp [plan, record]),
    res.slots ⟨.r10, -8, 4⟩ (.head _), res.destination (by decide +kernel), res.stopped⟩

example : ∃ z, Path (chain 32 plan.ops) 0 (initial 0x800000000000) (List.replicate 5 .tau) z ∧
    z.isa.regs.get .r10 = 0x1234 ∧ z.isa.stopped = true := by
  obtain ⟨z, path, res⟩ := execute plan 0 (initial 0x800000000000) (List.Subset.refl _) rfl
    (by decide +kernel)
  exact ⟨z, path, res.slots ⟨.r10, -8, 4⟩ (.head _), res.stopped⟩

-- Reject a stale displacement, base clobber, duplicate destination, store,
-- indexed jump, changed comparison, changed addend and merged boundaries.
example : check 32 (setup ++ loads) {plan with record := {record with target := 8}} = false :=
  by decide +kernel
#guard (recognize 32 [[0x48, 0x8b, 0x12], [0xff, 0x62, 8]]).isNone
#guard (recognize 32 [[0x48, 0x8b, 2], [0x48, 0x8b, 0x42, 8], [0xff, 0x62, 16]]).isNone
#guard (recognize 32 [[0x48, 0x89, 2], [0xff, 0x62, 8]]).isNone
#guard (recognize 32 [[0x48, 0x8b, 2], [0xff, 0x64, 0xca, 8]]).isNone
#guard (recognize 32 (setup.set 1 [0x83, 0xfa, 2] ++ loads)).isNone
#guard (recognize 32 (setup.set 2 [0x11, 0xc1] ++ loads)).isNone
#guard (recognize 32 [loads.flatten]).isNone
-- A restore cannot overwrite its adjusted result or use a source
-- clobbered by the initial XOR.
#guard (recognize 32 (setup ++ [[0x49, 0x8b, 0x48, 0xf8], [0x41, 0xff, 0x60, 16]])).isNone
#guard (recognize 32 ([[0x31, 0xc9], [0x83, 0xf9, 1], [0x11, 0xc9]] ++ loads)).isNone
