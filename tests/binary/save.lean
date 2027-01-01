import Solver.Certificate.LinkedResume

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
    (43 <<< 256) + (43 <<< 320) + (1 <<< 384)
  let saveBits := 0xc3c031084e8948240c8b480e894808244c8d48f84e894c
  let bits := saveBits + (0x0860ff41208b49f8488b4df81101ff83c0315941 <<< 184)
  ⟨163, .leaf (elf + (ph <<< 512) + (bits <<< 960))⟩

private def text : Mapping := ⟨120, 43, 4096, 43, false⟩
private def img : Image := ⟨4096, [text.segment file]⟩

private theorem parsed : parse file.bytes false = some img := by
  unfold img
  apply File.parsed (off := 64) (stride := 56) (count := 1)
  · decide +kernel
  · simp only [headers, header, File.le_eq, File.length] <;> rfl
  · simp only [check, List.all_cons, List.all_nil, text, Mapping.segment, File.segment_size]
    decide +kernel

private theorem save : Save.Linked file 4096 code spec fields :=
  Save.linked (r := text) parsed (by decide +kernel) (.head _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- RET lands at POP R9. The next fragment reads the record via R8,
-- normalizes EDI into EAX, restores R9 and RSP, and jumps back to POP.
private def loads : Control.Body :=
  [[0x31, 0xc0], [0x83, 0xff, 1], [0x11, 0xf8], [0x4d, 0x8b, 0x48, 0xf8],
   [0x49, 0x8b, 0x20], [0x41, 0xff, 0x60, 8]]
private def record : Restore.Record := ⟨.r8, [⟨.r9, -8, 4⟩, ⟨.rsp, 0, 3⟩], 8, 4⟩
private def adj : Restore.Adjustment := ⟨.rax, .rdi, 2, 3, 2⟩

private theorem restore : Restore.Linked file 4121 loads ⟨record, some adj⟩ :=
  Restore.linked (r := text) parsed (by decide +kernel) (.head _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem pair : Resume.Linked file 4096 code spec fields 4121 loads record adj :=
  Resume.linked save restore (by decide +kernel)

-- Replay the pair after rebasing both PCs. Each modified half below still
-- decodes independently, but the register or continuation slots disagree.
open Solver.Certificate.LinkedResume in
example : Verified 4096 4121 0x400000 code loads := verified (by decide +kernel)

#guard (propose 4096 (code.set 0 [0x4c, 0x89, 0x46, 0xf8])).isSome
#guard !Solver.Certificate.LinkedResume.check 4096
  (code.set 0 [0x4c, 0x89, 0x46, 0xf8]) 4121 loads
#guard (Restore.recognize 4121 (loads.set 5 [0x41, 0xff, 0x60, 9])).isSome
#guard !Solver.Certificate.LinkedResume.check 4096 code 4121
  (loads.set 5 [0x41, 0xff, 0x60, 9])

-- Reordering loads is harmless. Swapping their offsets, omitting SP,
-- changing the jump slot or adjusting the wrong register breaks the pair.
example : Resume.Compatible spec fields {record with slots := record.slots.reverse} adj :=
  by decide +kernel
example : ¬ Resume.Compatible spec fields
    {record with slots := [⟨.r9, 0, 3⟩, ⟨.rsp, -8, 4⟩]} adj := by decide +kernel
example : ¬ Resume.Compatible spec fields {record with slots := record.slots.take 1} adj :=
  by decide +kernel
example : ¬ Resume.Compatible spec fields {record with target := 9} adj := by decide +kernel
example : ¬ Resume.Compatible spec fields record {adj with dst := .rcx} := by decide +kernel

open Solver.Core

private def pop : Slice := ⟨4119, [0x41, 0x59]⟩
private def windows := layout 4096 code ++ layout 4121 loads ++ [pop]

example (p : Platform) (before : PhysicalMemory) (s : MachineState (platform p)) (i : CpuId)
    (init : s.memory = load img before) (a : State) (entry : (s.cpus i).arch = a)
    (start : a.isa.rip.toNat = 4096) (live : a.isa.stopped = false)
    (safe : Protected spec fields a) (pc : saved a = 4119)
    (base : a.isa.regs.get .r8 = a.isa.regs.get .rsi) :
    ∃ v, Steps (machine p (fromBytes windows)) s (List.replicate 14 .tau) v ∧
      let z : State := (v.cpus i).arch
      z.isa.rip = 4119 ∧ z.isa.regs.get .rsp = a.isa.regs.get .rsp + 8 ∧
      z.isa.regs.get .r9 = a.isa.regs.get .r9 ∧ z.isa.regs.get .rax ≠ 0 := by
  obtain ⟨_, im, h, _, run⟩ := pair
  have eq := Option.some.inj (h.symm.trans parsed)
  subst im
  have beginRun := run before p [pop] s init i
  rw [entry] at beginRun
  obtain ⟨t, first, ret, _, next⟩ := beginRun start live safe (by rw [pc]; decide +kernel)
  let b : State := (t.cpus i).arch
  have mem : t.memory = load img before := by
    refine Steps.invariant_induction (Inv := fun v => v.memory = load img before) ?_ first init
    exact fun _ _ _ e step => (text_preserved step).trans e
  have fetchPop : fetch t.memory pop.pc pop.bytes.length = pop.bytes := by
    rw [mem, fetch_slice (r := text) (f := file) (exec := true) (by decide +kernel)
      (show text.segment file ∈ img.segments from .head _)
      (load_loaded (parse_check parsed) before) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  let op : Insn := .user ⟨.pop .q (.reg .r9), 2⟩
  let c := retire b (((b.isa.popValue .q).2.setReg .q .r9 (b.isa.popValue .q).1).advance 2)
  let u := replaceCpu t i { t.cpus i with arch := c }
  have step : (machine p (fromBytes windows)).step t .tau u := by
    refine ⟨i, op, ⟨pop, List.mem_append_right _ (.head _), ?_, ?_⟩,
      ⟨ret.live, by simp [op]⟩, rfl, ?_⟩
    · rw [ret.pc, pc]; rfl
    · rw [fetchPop]; decide +kernel
    · simp [u, effect, op, X86.step, ret.live, Cpu.writeOperand, c, b, Cpu.advance,
        Cpu.popValue, Cpu.setReg, Cpu.setRip]
  have tail := next _ u (Steps.single step)
  have cpu : (u.cpus i).arch = c := by simp [u, replaceCpu]; rfl
  rw [cpu] at tail
  have dest : c.isa.rip.toNat = 4121 := by
    change (b.isa.rip + 2).toNat = 4121
    rw [show b.isa.rip = 4119 from ret.pc.trans pc]; rfl
  have keep : Resume.Preserved spec fields record a b c :=
    ⟨(ret.regs .r8 (by decide) (by decide) (by decide)).trans base, fun _ _ => rfl⟩
  obtain ⟨v, _, path, post⟩ := tail dest ret.live keep
  exact ⟨v, path, post.pc.trans (ret.pc.trans pc), post.sp.trans ret.sp,
    post.regs (.r9, ⟨-8, 4⟩) (.head _), post.nonzero⟩
