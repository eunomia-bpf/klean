import Solver.EndToEnd.LinkedLeaf

/-! Direct calls in executable ELF64 segments. The call and callee share a
byte store. In particular the callee sees the pushed return address and
the only separation required for replay is between that slot and its code. -/
namespace Solver.EndToEnd.LinkedCall
open Solver.Core Solver.Certificate.Linked Solver.Machine X86 LinkedLeaf

structure Site where
  pc : Nat
  disp : BitVec 32
  target : Nat

def Site.next (r : Site) := BitVec.ofNat 64 r.pc + 5
def Site.encoding (r : Site) := (Isa.Jit.X64.encode (.call r.disp)).map UInt8.ofBitVec

def checkSite (f : File) (g : Segment) (r : Site) : Bool :=
  decide (g.virtualAddress ≤ r.pc ∧ r.pc + 5 < g.virtualAddress + g.fileSize ∧
    g.virtualAddress ≤ r.target ∧ r.target < g.virtualAddress + g.fileSize ∧
    g.virtualAddress + g.fileSize ≤ 2^64 ∧ canonical r.next = true ∧
    canonical (BitVec.ofNat 64 r.target) = true ∧
    r.next + r.disp.signExtend 64 = BitVec.ofNat 64 r.target) &&
  Image.fetch (bytes f g) r.pc 5 == r.encoding

def call (r : Site) (s : Cpu) : Option Cpu :=
  if Image.fetch (physical s.mem) s.rip.toNat 5 == r.encoding then
    some (X86.step (Isa.Jit.X64.instr (.call r.disp)) s)
  else none

def enter (r : Site) (s : Cpu) : Cpu :=
  (s.push .q r.next).setRip (BitVec.ofNat 64 r.target)

def slot (s : Cpu) := Mem.span .q (s.regs.get .rsp - 8)

def Frame (s t : Cpu) : Prop := ∀ x ∉ slot s, t.mem.read x = s.mem.read x

structure Arrives (r : Site) (s t : Cpu) : Prop where
  live : t.stopped = false
  pc : t.rip.toNat = r.target
  sp : t.regs.get .rsp = s.regs.get .rsp - 8
  link : saved t = r.next
  frame : Frame s t

structure Returns (r : Site) (s t : Cpu) : Prop where
  live : t.stopped = false
  pc : t.rip = r.next
  sp : t.regs.get .rsp = s.regs.get .rsp
  frame : Frame s t
  pushed : t.mem = (enter r s).mem

def Realizes (i : CpuId) (init : State) (eval : Cpu → Option Cpu)
    (effect : Cpu → Cpu) (post : Cpu → Cpu → Prop) : Prop :=
  let M := machine i eval
  M.step init .tau (put i init (effect (cpu i init)) true) ∧
  ContractSatisfied M init (effectContract i init post (fun _ t => t.memory = physical (cpu i t).mem)) ∧
  ∃ sim : ForwardSim M (machine i (fun c => some (effect c))) some, sim.rel init init

theorem realizes {i : CpuId} {init : State} {eval : Cpu → Option Cpu}
    {effect : Cpu → Cpu} {post : Cpu → Cpu → Prop} (start : (init.cpus i).control = false)
    (eq : eval (cpu i init) = some (effect (cpu i init))) (ok : post (cpu i init) (effect (cpu i init))) :
    Realizes i init eval effect post := by
  obtain ⟨step, sat⟩ := single (i := i) (eval := eval) (init := init) post
    (fun _ t => t.memory = physical (cpu i t).mem) start eq ok (by rw [cpu_put]; rfl)
  exact ⟨step, sat, simulation i eval effect init eq, rfl, Or.inl rfl⟩

private theorem pushed_frame (r : Site) (arch : Arch.X86.State)
    (pc : arch.isa.rip = BitVec.ofNat 64 r.pc) : Frame arch.isa (enter r arch.isa) := by
  intro x hx
  have h := (Isa.Jit.Continuation.X64.direct_frame sequential r.disp arch .rax x
    (by decide) hx).1
  have same := congrArg Prod.snd h
  simp only [Isa.Jit.Continuation.X64.direct, Isa.Jit.Continuation.X64.row, Arch.X86.retire] at same
  rw [pc] at same
  exact same

theorem arrives {f : File} {g : Segment} {r : Site} (ok : checkSite f g r = true)
    (i : CpuId) (s : State) :
    let a := cpu i (loadAt f g r.pc i s)
    call r a = some (enter r a) ∧ Arrives r a (enter r a) := by
  obtain ⟨bounds, code⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo, hi, _, dst, limit, _, valid, target⟩ := of_decide_eq_true bounds
  intro a
  have pc : a.rip = BitVec.ofNat 64 r.pc := by unfold a loadAt; rw [cpu_put]
  have live : a.stopped = false := by unfold a loadAt; rw [cpu_put]; rfl
  have fetch : Image.fetch (physical a.mem) a.rip.toNat 5 = Image.fetch (bytes f g) r.pc 5 := by
    rw [pc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold a loadAt
    rw [cpu_put]
    exact install_fetch _ _ _ _ _ _ lo (by omega) limit
  constructor
  · rw [call, fetch, ite_eq_left code]
    change some (X86.step ⟨.call (.rel (r.disp.signExtend 64)), 5⟩ a) = _
    simp [Site.next] at target
    simp [X86.step, live, pc, enter, Site.next]
    rw [target, ite_eq_left valid]
  · refine ⟨live, Nat.mod_eq_of_lt (by omega), ?_, ?_, ?_⟩
    · simp [enter, Cpu.setRip, Cpu.push, Cpu.setReg, Value.writeView, Size.bytes]
    · simp [enter, saved, Cpu.setRip, Cpu.push, Cpu.setReg, Value.writeView,
        Cpu.readMem, Cpu.writeMem, Arch.X86.readBack]
    · exact pushed_frame r ((loadAt f g r.pc i s).cpus i).arch pc

/-- The slot can be anywhere outside the instructions the callee fetches.
Data operands are free to alias it. -/
def Separate (s : Cpu) (pc len : Nat) : Prop :=
  ∀ a, pc ≤ a → a < pc + len → BitVec.ofNat 64 a ∉ slot s

theorem frame_fetch {s t : Cpu} {pc len : Nat} (h : Frame s t)
    (sep : Separate s pc len) :
    Image.fetch (physical t.mem) pc len = Image.fetch (physical s.mem) pc len := by
  induction len generalizing pc with
  | zero => rfl
  | succ n ih =>
    have head := h _ (sep pc (by omega) (by omega))
    have tail : Separate s (pc + 1) n := fun a lo hi => sep a (by omega) (by omega)
    rw [Image.fetch, Image.fetch, ih tail]
    exact congrArg (fun b => UInt8.ofBitVec b :: Image.fetch (physical s.mem) (pc + 1) n) head

def invoke (r : Site) (n : Nat) (s : Cpu) : Option Cpu :=
  (call r s).bind (run .ret n n)

def summary (r : Site) (nodes : List Node) (s : Cpu) : Cpu :=
  graph .ret nodes (enter r s)

def RoundTrip (f : File) (g : Segment) (r : Site) (n : Nat) : Prop :=
  ∃ nodes, lift .ret n (Image.fetch (bytes f g) r.target n) = some nodes ∧
    ∀ (i : CpuId) (s : State), let init := loadAt f g r.pc i s
      Separate (cpu i init) r.target n →
      Realizes i init (invoke r n) (summary r nodes) (Returns r)

theorem roundTrip {f : File} {g : Segment} {r : Site} {n : Nat}
    (ok : checkSite f g r = true) (body : check f g ⟨r.target, n, .ret⟩ = true) :
    RoundTrip f g r n := by
  have next := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.2.2.2.2.1
  obtain ⟨bounds, good⟩ := Bool.and_eq_true_iff.mp body
  obtain ⟨lo, hi, limit, _, _⟩ := of_decide_eq_true bounds
  change g.virtualAddress ≤ r.target at lo
  change r.target + n ≤ g.virtualAddress + g.fileSize at hi
  split at good
  · contradiction
  rename_i nodes lifted
  refine ⟨nodes, lifted, ?_⟩
  intro i s init sep
  let a := cpu i init
  let b := enter r a
  obtain ⟨eq, h⟩ := arrives ok i s
  have fetch : Image.fetch (physical b.mem) b.rip.toNat n =
      Image.fetch (bytes f g) r.target n := by
    rw [show b.rip.toNat = r.target from h.pc, frame_fetch h.frame sep]
    change Image.fetch (physical (cpu i (loadAt f g r.pc i s)).mem) r.target n = _
    unfold loadAt
    rw [cpu_put]
    exact install_fetch _ _ _ _ _ _ lo hi limit
  have bound : b.rip.toNat + n ≤ 2^64 := by
    rw [show b.rip.toNat = r.target from h.pc]; omega
  have runOk := refetch b h.live bound (fetch.symm ▸ lifted)
  have valid : canonical (saved b) := h.link.symm ▸ next
  obtain ⟨effects, mem, pc, sp, live⟩ := block_sound .ret nodes (lift_safe lifted) b h.live _ rfl valid
  rw [effects] at runOk
  apply realizes (init := init) (control_put ..)
  · unfold invoke
    rw [show call r (cpu i init) = some b from eq]
    exact runOk
  · refine ⟨live, pc.trans h.link, ?_, ?_, mem⟩
    · change (graph .ret nodes b).regs.get .rsp = a.regs.get .rsp
      rw [sp, show b.regs.get .rsp = a.regs.get .rsp - 8 from h.sp]
      exact BitVec.sub_add_cancel _ _
    · intro x outside
      unfold summary
      change (graph .ret nodes b).mem.read x = _
      rw [mem]
      exact h.frame x outside

def Verified (f : File) (idx : Nat) (g : Segment) (r : Site) : Prop :=
  segment f idx = some g ∧
  (∀ i s, Realizes i (loadAt f g r.pc i s) (call r) (enter r) (Arrives r)) ∧
  ∀ n, check f g ⟨r.target, n, .ret⟩ = true → RoundTrip f g r n

theorem batch {f : File} {idx : Nat} {g : Segment} {rows : List Site}
    (header : segment f idx = some g) (checked : rows.all (checkSite f g) = true) :
    ∀ r ∈ rows, Verified f idx g r := by
  intro r hr
  have ok := List.all_eq_true.mp checked r hr
  refine ⟨header, ?_, fun _ => roundTrip ok⟩
  intro i s
  obtain ⟨eq, arr⟩ := arrives ok i s
  exact realizes (control_put ..) eq arr

theorem returnsBatch {f : File} {idx : Nat} {g : Segment} {rows : List (Site × Nat)}
    (header : segment f idx = some g)
    (checked : rows.all (fun p => checkSite f g p.1 && check f g ⟨p.1.target, p.2, .ret⟩) = true) :
    segment f idx = some g ∧ ∀ p ∈ rows, RoundTrip f g p.1 p.2 := by
  refine ⟨header, ?_⟩
  intro p hp
  obtain ⟨site, body⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked p hp)
  exact roundTrip site body

end Solver.EndToEnd.LinkedCall
