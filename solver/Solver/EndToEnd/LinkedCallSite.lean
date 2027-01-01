import Solver.Certificate.LoadMap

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

end Solver.EndToEnd.LinkedCallSite
