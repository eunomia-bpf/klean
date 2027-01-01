import Solver.Certificate.LoadMap
import Solver.Binary.Save

/-! Direct calls anywhere in executable text. The instruction at the saved
continuation is fetched from the load image, without assuming a return. -/
namespace Solver.EndToEnd.LinkedCallSite
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 _root_.X86

structure Site where
  call : Slice
  target : Slice
  continuation : List UInt8

def Site.next (x : Site) := x.call.pc + x.call.bytes.length
def Site.nr (x : Site) := BitVec.ofNat 64 x.next

def matchesCall (x : Site) : Bool :=
  match decode x.call.bytes with
  | some (.user ⟨.call (.rel d), n⟩) =>
    n == x.call.bytes.length && x.nr.toNat == x.next && canonical x.nr &&
    canonical (x.nr + d) && (x.nr + d).toNat == x.target.pc
  | _ => false

def backed (f : File) (r : Mapping) (pc : Nat) (bs : List UInt8) : Bool :=
  decide (r.base ≤ pc ∧ pc + bs.length ≤ r.base + r.len ∧ pc + bs.length ≤ 2^64) &&
    f.slice (r.off + (pc - r.base)) bs.length == bs

def inspect (f : File) (src dst cont : Mapping) (x : Site) : Bool :=
  backed f src x.call.pc x.call.bytes && backed f dst x.target.pc x.target.bytes &&
  backed f cont x.next x.continuation && matchesCall x &&
  (decode x.target.bytes).isSome && (decode x.continuation).isSome

def Executed (x : Site) (g : Graph) (m : PhysicalMemory) (first resume : Insn) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : State := (s.cpus i).arch
    s.memory = m → a.isa.rip.toNat = x.call.pc → a.isa.stopped = false →
    ∃ t, (machine p (fromBytes [x.call])).step s .tau t ∧
      (machine p (fromGraph g)).step s .tau t ∧
      let b : State := (t.cpus i).arch
      let sp := b.isa.regs.get .rsp
      let saved := b.isa.mem.readSize .q sp
      b.isa.stopped = false ∧ b.isa.rip.toNat = x.target.pc ∧
      b.isa.regs = a.isa.regs.set .rsp sp ∧
      sp = a.isa.regs.get .rsp - 8 ∧ saved.toNat = x.next ∧
      decode (fetch t.memory b.isa.rip.toNat x.target.bytes.length) = some first ∧
      decode (fetch t.memory saved.toNat x.continuation.length) = some resume

theorem execute {x : Site} {g : Graph} {m : PhysicalMemory} {d : Val} {first resume : Insn}
    (lifted : lift [x.call] = some g) (bound : Bound [x.call] m)
    (call : decode x.call.bytes = some (.user ⟨.call (.rel d), x.call.bytes.length⟩))
    (next : x.nr.toNat = x.next) (canon : canonical (x.nr + d) = true)
    (target : (x.nr + d).toNat = x.target.pc)
    (hit : decode (fetch m x.target.pc x.target.bytes.length) = some first)
    (back : decode (fetch m x.next x.continuation.length) = some resume) :
    Executed x g m first resume := by
  intro p s i a mem rip live
  let u : Instr := ⟨.call (.rel d), x.call.bytes.length⟩
  let t := replaceCpu s i { s.cpus i with arch := retire a (X86.step u a.isa) }
  have step : (machine p (fromBytes [x.call])).step s .tau t := by
    refine ⟨i, .user u, ⟨x.call, by simp, rip.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩
    rw [mem, bound x.call (by simp)]
    exact call
  have addr : a.isa.rip + BitVec.ofNat 64 x.call.bytes.length = x.nr := by
    simp only [Site.nr, Site.next, ← rip, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have result : ((t.cpus i).arch : State).isa =
      (a.isa.push .q x.nr).setRip (x.nr + d) := by
    have legal : (Op.call (.rel d)).lockIllegal = false := rfl
    simp only [t, replaceCpu, ↓reduceIte, retire, u, X86.step, live, legal,
      Bool.false_eq_true, addr, canon]
  refine ⟨t, step, (step_iff lifted (mem.symm ▸ bound)).mp step, ?_⟩
  dsimp only
  rw [result, text_preserved step, mem]
  simp only [Cpu.push, Size.bytes, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Value.writeView_q,
    Regs.get_set_same, Bool.false_eq_true, ite_false, show BitVec.ofNat 64 8 = 8 from rfl,
    readBack, next, target, true_and]
  exact ⟨live, hit, back⟩

def Executable (f : File) (img : Image) (pc len : Nat) : Prop :=
  ∃ seg : Mapping, seg.ok f ∧ seg.segment f true ∈ img.segments ∧
    seg.base ≤ pc ∧ pc + len ≤ seg.base + seg.len ∧ pc + len ≤ 2^64

def Receipt (f : File) (img : Image) (x : Site) : Prop :=
  parse f.bytes false = some img ∧ canonical x.nr = true ∧
  Executable f img x.call.pc x.call.bytes.length ∧
  Executable f img x.target.pc x.target.bytes.length ∧
  Executable f img x.next x.continuation.length ∧
  ∃ g d first resume, lift [x.call] = some g ∧
    decode x.call.bytes = some (.user ⟨.call (.rel d), x.call.bytes.length⟩) ∧
    (x.nr + d).toNat = x.target.pc ∧ decode x.target.bytes = some first ∧
    decode x.continuation = some resume ∧
    ∀ prior, let m := load img prior
      Bound [x.call] m ∧ fetch m x.target.pc x.target.bytes.length = x.target.bytes ∧
      fetch m x.next x.continuation.length = x.continuation ∧ Executed x g m first resume

theorem batch {f : File} {img : Image} {src dst cont : Mapping} {xs : List Site}
    (parsed : parse f.bytes false = some img)
    (sv : src.ok f) (sm : src.segment f ∈ img.segments)
    (dv : dst.ok f) (dm : dst.segment f ∈ img.segments)
    (cv : cont.ok f) (cm : cont.segment f ∈ img.segments)
    (ok : xs.all (inspect f src dst cont) = true) :
    ∀ x ∈ xs, Receipt f img x := by
  intro x hx
  have h := List.all_eq_true.mp ok x hx
  simp only [inspect, backed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨sl, sh, fits⟩, bs⟩, ⟨dl, dh, dt⟩, bd⟩, ⟨cl, ch, ct⟩, bc⟩, good⟩,
    first, fd⟩, resume, rd⟩ := h
  unfold matchesCall at good
  split at good <;> try contradiction
  next d n call =>
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    obtain ⟨⟨⟨⟨rfl, next⟩, canonicalNext⟩, canon⟩, target⟩ := good
    let g : Graph := [(x.call.pc, .user ⟨.call (.rel d), x.call.bytes.length⟩)]
    have lifted : lift [x.call] = some g := by simp [lift, guard, fits, call, g]
    refine ⟨parsed, canonicalNext, ⟨src, sv, sm, sl, sh, fits⟩,
      ⟨dst, dv, dm, dl, dh, dt⟩, ⟨cont, cv, cm, cl, ch, ct⟩,
      g, d, first, resume, lifted, call, target, fd, rd,
      fun prior => ?_⟩
    have loaded := load_loaded (parse_check parsed) prior
    have bound : Bound [x.call] (load img prior) := by
      intro y hy
      obtain rfl := List.mem_singleton.mp hy
      exact (fetch_slice sv sm loaded sl sh).trans bs
    have hit := (fetch_slice dv dm loaded dl dh).trans bd
    have back := (fetch_slice cv cm loaded cl ch).trans bc
    exact ⟨bound, hit, back, execute lifted bound call next canon target
      (hit.symm ▸ fd) (back.symm ▸ rd)⟩

/-- A nonempty suffix places the PUSH immediately after a landing instruction. -/
structure SaveSite where
  site : Site
  suffix : List UInt8
  reg : GPR
  width : Nat

def SaveSite.push (x : SaveSite) : Slice :=
  let t := x.site.target
  if x.suffix = [] then t else ⟨t.pc + t.bytes.length, x.suffix⟩

def inspectSave (f : File) (dst : Mapping) (x : SaveSite) : Bool :=
  let t := x.site.target
  decide (x.width = Size.q.bytes ∧
    decode x.push.bytes = some (.user ⟨.push .q (.reg x.reg), x.push.bytes.length⟩) ∧
    (x.suffix ≠ [] → decode t.bytes = some (.user ⟨.endbr64, t.bytes.length⟩))) &&
  backed f dst x.push.pc x.push.bytes

variable {p : Platform}

def Both (x : Slice) (s t : MachineState (platform p)) : Prop :=
  ∃ g, lift [x] = some g ∧ (machine p (fromBytes [x])).step s .tau t ∧
    (machine p (fromGraph g)).step s .tau t

theorem retireAt {x : Slice} {s : MachineState (platform p)} {i : CpuId} {op : X86.Op}
    (fits : x.pc + x.bytes.length ≤ 2^64)
    (dec : decode x.bytes = some (.user ⟨op, x.bytes.length⟩))
    (hit : fetch s.memory x.pc x.bytes.length = x.bytes)
    (pc : ((s.cpus i).arch : State).isa.rip.toNat = x.pc)
    (live : ((s.cpus i).arch : State).isa.stopped = false) :
    ∃ t, Both x s t ∧ t.memory = s.memory ∧
      ((t.cpus i).arch : State).isa = X86.step ⟨op, x.bytes.length⟩ ((s.cpus i).arch : State).isa := by
  let u : Instr := ⟨op, x.bytes.length⟩
  let a : State := (s.cpus i).arch
  let t := replaceCpu s i { s.cpus i with arch := retire a (X86.step u a.isa) }
  have lifted : lift [x] = some [(x.pc, .user u)] := by simp [lift, guard, fits, dec, u]
  have bound : Bound [x] s.memory := by simpa [Bound]
  have step : (machine p (fromBytes [x])).step s .tau t := by
    exact ⟨i, .user u, ⟨x, by simp, pc.symm, by rw [hit]; exact dec⟩,
      ⟨live, by simp⟩, rfl, rfl⟩
  exact ⟨t, ⟨_, lifted, step, (step_iff lifted bound).mp step⟩, text_preserved step,
    by simp only [t, replaceCpu, ↓reduceIte, retire]; rfl⟩

/-- The older word lies exactly eight bytes above the new one, even across zero. -/
theorem pushWords (c : Cpu) (v nr : Val) :
    let sp := c.regs.get .rsp
    let z := (c.push .q v).setRip nr
    z.regs.get .rsp = sp - 8 ∧ z.mem.readSize .q (sp - 8) = v ∧
    z.mem.readSize .q sp = c.mem.readSize .q sp := by
  let sp := c.regs.get .rsp
  simp only [Cpu.push, Cpu.setRip, Cpu.writeMem, Cpu.setReg, Size.bytes, Value.writeView_q,
    Bool.false_eq_true, ite_false, Regs.get_set_same, show BitVec.ofNat 64 8 = 8 from rfl,
    readBack, true_and]
  rw [BitVec.sub_eq_add_neg]
  apply Save.preserved
  have h : sp - (sp + -8) = 8 := by
    rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm, BitVec.add_neg_eq_sub, BitVec.sub_add_cancel]
  change Save.Separate sp (sp + -8)
  unfold Save.Separate
  rw [h, BitVec.add_comm sp, BitVec.add_sub_cancel]
  decide

def Saved (x : SaveSite) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : State := (s.cpus i).arch
    let sp := a.isa.regs.get .rsp
    s.memory = m → a.isa.rip.toNat = x.site.call.pc → a.isa.stopped = false →
    ∃ t u z, Both x.site.call s t ∧
      (if x.suffix = [] then u = t else Both x.site.target t u) ∧ Both x.push u z ∧
      let c := ((z.cpus i).arch : State).isa
      c.stopped = false ∧ c.regs.get .rsp = sp - 16 ∧
      c.mem.readSize .q (sp - 16) = (a.isa.regs.set .rsp (sp - 8)).get x.reg ∧
      (c.mem.readSize .q (sp - 8)).toNat = x.site.next

def SaveReceipt (f : File) (img : Image) (x : SaveSite) : Prop :=
  Receipt f img x.site ∧ Executable f img x.push.pc x.push.bytes.length ∧
  x.width = Size.q.bytes ∧
  decode x.push.bytes = some (.user ⟨.push .q (.reg x.reg), x.push.bytes.length⟩) ∧
  ∀ prior, Saved x (load img prior)

theorem save {f : File} {img : Image} {dst : Mapping} {x : SaveSite}
    (dv : dst.ok f) (dm : dst.segment f ∈ img.segments)
    (call : Receipt f img x.site) (ok : inspectSave f dst x = true) :
    SaveReceipt f img x := by
  simp only [inspectSave, backed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨width, push, landing⟩, ⟨lo, hi, fits⟩, raw⟩ := ok
  refine ⟨call, ⟨dst, dv, dm, lo, hi, fits⟩, width, push, ?_⟩
  obtain ⟨parsed, _, _, ⟨_, _, _, _, _, endFits⟩, _, g, _, _, _, lifted, _, _, _, _, run⟩ := call
  intro prior p s i a sp mem rip live
  obtain ⟨_, first, _, exec⟩ := run prior
  obtain ⟨t, step, graph, active, target, regs, stack, saved, _, _⟩ := exec p s i mem rip live
  have text := (text_preserved step).trans mem
  let b := ((t.cpus i).arch : State).isa
  have readyPush : ∃ u : MachineState (platform p),
      (if x.suffix = [] then u = t else Both x.site.target t u) ∧ u.memory = t.memory ∧
      let c := ((u.cpus i).arch : State).isa
      c.rip.toNat = x.push.pc ∧ c.stopped = false ∧ c.mem = b.mem ∧ c.regs = b.regs := by
    by_cases h : x.suffix = []
    · exact ⟨t, by simp [h], rfl, by simpa [SaveSite.push, h] using target, active, rfl, rfl⟩
    have hit := text.symm ▸ first
    obtain ⟨u, both, keep, result⟩ := retireAt endFits (landing h) hit target active
    refine ⟨u, by simpa [h] using both, keep, ?_⟩
    dsimp only
    rw [result]
    have legal : X86.Op.endbr64.lockIllegal = false := rfl
    simp only [X86.step, active, legal, Bool.false_eq_true, ite_false, Cpu.setRip,
      SaveSite.push, h, BitVec.toNat_add, BitVec.toNat_ofNat, target]
    have limit : x.site.target.pc + x.site.target.bytes.length < 2^64 := by
      have small : x.push.pc < 2^64 := by
        have nonempty : x.push.bytes ≠ [] := by simp [SaveSite.push, h]
        have := List.length_pos_iff.mpr nonempty
        omega
      simpa [SaveSite.push, h] using small
    rw [Nat.mod_eq_of_lt (show x.site.target.bytes.length < 2^64 by omega), Nat.mod_eq_of_lt limit]
    exact ⟨rfl, active, rfl, rfl⟩
  obtain ⟨u, via, keep, pc, running, memory, same⟩ := readyPush
  have hit := (fetch_slice dv dm (load_loaded (parse_check parsed) prior) lo hi).trans raw
  rw [← text, ← keep] at hit
  obtain ⟨z, both, _, result⟩ := retireAt fits push hit pc running
  refine ⟨t, u, z, ⟨g, lifted, step, graph⟩, via, both, ?_⟩
  dsimp only
  rw [result]
  have legal : (X86.Op.push .q (.reg x.reg)).lockIllegal = false := rfl
  let c := ((u.cpus i).arch : State).isa
  have words := pushWords c (c.regs.get x.reg) (c.rip + BitVec.ofNat 64 x.push.bytes.length)
  have sp' : c.regs.get .rsp = sp - 8 := by rw [show c.regs = b.regs from same]; exact stack
  have value : c.regs = a.isa.regs.set .rsp (sp - 8) := same.trans (regs.trans (by rw [stack]))
  dsimp only at words
  rw [sp', BitVec.sub_sub, show (8 : Val) + 8 = 16 from rfl] at words
  simp only [X86.step, running, legal, Bool.false_eq_true, ite_false, Cpu.readOperand,
    Cpu.getReg, Value.trunc_q]
  refine ⟨running, words.1, words.2.1.trans (congrArg (fun rs : Regs => rs.get x.reg) value), ?_⟩
  rw [words.2.2, show c.mem = b.mem from memory, ← show b.regs.get .rsp = sp - 8 from stack]
  exact saved

theorem batchSaves {f : File} {img : Image} {src dst cont : Mapping} {xs : List SaveSite}
    (parsed : parse f.bytes false = some img)
    (sv : src.ok f) (sm : src.segment f ∈ img.segments)
    (dv : dst.ok f) (dm : dst.segment f ∈ img.segments)
    (cv : cont.ok f) (cm : cont.segment f ∈ img.segments)
    (ok : xs.all (fun x => inspect f src dst cont x.site && inspectSave f dst x) = true) :
    ∀ x ∈ xs, SaveReceipt f img x := by
  intro x hx
  obtain ⟨call, check⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok x hx)
  exact save dv dm (batch (xs := [x.site]) parsed sv sm dv dm cv cm (by simpa) _ (by simp)) check

end Solver.EndToEnd.LinkedCallSite
