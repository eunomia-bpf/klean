import Solver.EndToEnd.LinkedExit

/-! Local control flow at backward conditional transfers. Only the three
instruction windows need to decode. No path to the site is assumed. -/
namespace Solver.EndToEnd.LinkedBackedge
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 _root_.X86

structure Site where
  branch : Slice
  target : Slice
  fall : Slice

def Site.code (x : Site) := [x.branch, x.target, x.fall]

def Site.next (x : Site) : Val :=
  BitVec.ofNat 64 x.branch.pc + BitVec.ofNat 64 x.branch.bytes.length

def Site.dest (x : Site) (taken : Bool) := if taken then x.target else x.fall

def within (e : LinkedExit.Entry) (w : Slice) : Prop :=
  e.base ≤ w.pc ∧ w.pc + w.bytes.length ≤ e.base + e.size

def inspect (f : File) (r : Mapping) (e : LinkedExit.Entry) (x : Site) : Bool :=
  (x.code.all fun w =>
    decide (e.base ≤ w.pc ∧ w.pc + w.bytes.length ≤ e.base + e.size) &&
    f.slice (r.off + (w.pc - r.base)) w.bytes.length == w.bytes) &&
  (lift x.code).isSome && (decode x.target.bytes).isSome && (decode x.fall.bytes).isSome &&
  match decode x.branch.bytes with
  | some (.user ⟨.jcc _ d, n⟩) =>
    n == x.branch.bytes.length && decide (x.target.pc < x.branch.pc) &&
    canonical (x.next + d) && (x.next + d).toNat == x.target.pc &&
    canonical x.next && x.next.toNat == x.fall.pc
  | _ => false

/-- The same CPU retires the branch and selects a complete instruction
in both representations, preserving all ISA state except RIP. -/
def Successor (x : Site) (g : Graph) (cc : Cc) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : State := (s.cpus i).arch
    let w := x.dest (cc.eval a.isa.flags)
    s.memory = m → a.isa.rip.toNat = x.branch.pc → a.isa.stopped = false →
    ∃ t, (machine p (fromBytes x.code)).step s .tau t ∧
      (machine p (fromGraph g)).step s .tau t ∧
      let b : State := (t.cpus i).arch
      b.isa = a.isa.setRip b.isa.rip ∧ b.isa.rip.toNat = w.pc ∧
      fetch t.memory b.isa.rip.toNat w.bytes.length = w.bytes ∧
      ∃ op, decode (fetch t.memory b.isa.rip.toNat w.bytes.length) = some op ∧
        (b.isa.rip.toNat, op) ∈ g

theorem successor {x : Site} {g : Graph} {cc : Cc} {d : Val} {m : PhysicalMemory}
    (lifted : lift x.code = some g) (bound : Bound x.code m)
    (branch : decode x.branch.bytes = some (.user ⟨.jcc cc d, x.branch.bytes.length⟩))
    (canon : canonical (x.next + d) = true) (back : (x.next + d).toNat = x.target.pc)
    (fall : x.next.toNat = x.fall.pc)
    (targets : ∀ taken, ∃ op, decode (x.dest taken).bytes = some op) :
    Successor x g cc m := by
  intro p s i a w mem rip live
  let u : Instr := ⟨.jcc cc d, x.branch.bytes.length⟩
  let t := replaceCpu s i { s.cpus i with arch := retire a (X86.step u a.isa) }
  have atSite : x.branch ∈ x.code := by simp [Site.code]
  have step : (machine p (fromBytes x.code)).step s .tau t := by
    refine ⟨i, .user u, ⟨x.branch, atSite, rip.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩
    rw [mem, bound _ atSite]
    exact branch
  have addr : a.isa.rip + BitVec.ofNat 64 x.branch.bytes.length = x.next := by
    simp [Site.next, ← rip]
  let pc := if cc.eval a.isa.flags then x.next + d else x.next
  have result : ((t.cpus i).arch : State).isa = a.isa.setRip pc := by
    have lock : (Op.jcc cc d).lockIllegal = false := rfl
    simp only [t, replaceCpu, ↓reduceIte, retire, u, X86.step, live, lock, Bool.false_eq_true,
      addr, Cpu.setRipChecked, canon]
    cases h : cc.eval a.isa.flags <;> simp [pc, h, Cpu.setRip]
  have hit : pc.toNat = w.pc := by
    cases h : cc.eval a.isa.flags <;> simp [pc, w, Site.dest, h, back, fall]
  have member : w ∈ x.code := by
    simp only [w, Site.dest]
    split <;> simp [Site.code]
  obtain ⟨op, dec⟩ := targets (cc.eval a.isa.flags)
  refine ⟨t, step, (step_iff lifted (mem.symm ▸ bound)).mp step, ?_⟩
  dsimp only
  rw [result, Cpu.setRip_rip, hit, text_preserved step, mem, bound _ member]
  exact ⟨rfl, rfl, rfl, op, dec, (lift_exact lifted _ _).mpr ⟨w, member, rfl, dec⟩⟩

def Receipt (f : File) (img : Image) (e : LinkedExit.Entry) (x : Site) : Prop :=
  parse f.bytes false = some img ∧ e.valid f = true ∧
  (∃ r : Mapping, r.ok f ∧ r.segment f ∈ img.segments ∧
    r.base ≤ e.base ∧ e.base + e.size ≤ r.base + r.len) ∧
  (∀ w ∈ x.code, within e w) ∧ x.target.pc < x.branch.pc ∧
  ∃ g cc d, lift x.code = some g ∧
    decode x.branch.bytes = some (.user ⟨.jcc cc d, x.branch.bytes.length⟩) ∧
    (x.next + d).toNat = x.target.pc ∧ x.next.toNat = x.fall.pc ∧
    ∀ prior, let m := load img prior
      Bound x.code m ∧ Successor x g cc m

theorem batch {f : File} {img : Image} {r : Mapping} {e : LinkedExit.Entry} {xs : List Site}
    (parsed : parse f.bytes false = some img)
    (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (symbol : e.valid f && decide (r.base ≤ e.base ∧ e.base + e.size ≤ r.base + r.len) = true)
    (ok : xs.all (inspect f r e) = true) : ∀ x ∈ xs, Receipt f img e x := by
  intro x hx
  have checked := List.all_eq_true.mp ok x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at symbol
  obtain ⟨sym, lo, hi⟩ := symbol
  simp only [inspect, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isSome_iff_exists] at checked
  obtain ⟨⟨⟨⟨windows, g, lifted⟩, target⟩, fall⟩, transfer⟩ := checked
  split at transfer <;> try contradiction
  next cc d n branch =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at transfer
    obtain ⟨⟨⟨⟨⟨rfl, lt⟩, canon⟩, back⟩, _⟩, nextPC⟩ := transfer
    refine ⟨parsed, sym, ⟨r, valid, seg, lo, hi⟩, fun w hw => (windows w hw).1, lt,
      g, cc, d, lifted, branch, back, nextPC, fun prior => ?_⟩
    have bound : Bound x.code (load img prior) := by
      intro w hw
      obtain ⟨⟨wl, wh⟩, bytes⟩ := windows w hw
      exact (fetch_slice valid seg (load_loaded (parse_check parsed) prior)
        (Nat.le_trans lo wl) (Nat.le_trans wh hi)).trans bytes
    refine ⟨bound, successor lifted bound branch canon back nextPC ?_⟩
    rintro (_ | _)
    · exact fall
    · exact target

end Solver.EndToEnd.LinkedBackedge
