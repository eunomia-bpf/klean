import Solver.Binary.Artifact
import Solver.Machine.Memory
import Solver.Machine.Relocation

/-! Linked flag capture across nested interrupt gates. The interval admits
controller and memory-system steps. Gate entry and return use architectural
frames, without executing handler code. As in BlockLift the ISA stack is
local and distinct from physical text and the memory-system queues. -/
namespace Solver.Machine.Interrupt.Save
open Solver.Core Solver.Binary Solver.Binary.Artifact
open Solver.Machine.Arch.X86 (State Gate irqPorts irqEnabled enter iretq pushfq savedFlags)
open _root_.X86 (GPR)

structure Context where
  count : Nat
  gate : Nat → State → Gate
  bad : Nat → State → State
  order : Memory.MemoryModel

abbrev base (p : Platform) (k : Context) := Memory.platform p k.order
abbrev world (p : Platform) (k : Context) := platform (Arch.X86.platform (base p k))
abbrev System (p : Platform) (k : Context) := MachineState (world p k)

variable {p : Platform} {k : Context} {i : CpuId} {s t : System p k}

def ports (p : Platform) (k : Context) := irqPorts (p := base p k) k.count k.gate k.bad

def interval (p : Platform) (k : Context) (x : Slice) : MachineSemantics (world p k) where
  step s l t := Step (ports p k) s l t ∨
    (Memory.Step (platform (Arch.X86.platform p)) k.order s l t ∧ Bound [x] t.memory)

/-- Each local service entry has a matching architectural frame. An inner
return can normalize reserved flag bits, so record only the ISA and IF
at depth zero. At positive depth the next return reads the saved flags. -/
def Paused (root : State) : List Nat → State → Prop
  | [], a => a.isa = root.isa ∧ irqEnabled a = irqEnabled root
  | v :: vs, a => ∃ b g, Paused root vs b ∧ a.isa = (enter b g v none).isa ∧
      a.frames = (enter b g v none).frames

private theorem resume {root : State} {vs : List Nat} {v : Nat}
    {c : CpuState (world p k)} (h : Paused root (v :: vs) c.arch) :
    Paused root vs ((ports p k).resume v c).arch := by
  obtain ⟨b, g, prev, isa, frames⟩ := h
  let f := Arch.X86.Frame.mk b.mode b.isa.rip (b.isa.regs.get .rsp) (Arch.X86.flags b) v none
  have eq : (enter b g v none).frames = f :: b.frames := by
    cases m : g.mask <;> simp [enter, m, Arch.X86.cli, f]
  let r := iretq c.arch f b.frames
  have result : ((ports p k).resume v c).arch = r := by
    simp [ports, irqPorts, frames, eq, r, f]
    rfl
  have restored : r.isa = b.isa := by
    have inv := Arch.X86.iretq_enter_isa b g v
    change (iretq (enter b g v none) f b.frames).isa = b.isa at inv
    simpa only [r, iretq, Arch.X86.restore, isa] using inv
  rw [result]
  cases vs with
  | nil =>
    have enabled : irqEnabled r = irqEnabled b := Arch.X86.flags_if b
    exact ⟨restored.trans prev.1, enabled.trans prev.2⟩
  | cons =>
    obtain ⟨u, gate, before, same, stack⟩ := prev
    exact ⟨u, gate, before, restored.trans same, stack⟩

def Invariant (x : Slice) (i : CpuId) (root : State) (s : System p k) : Prop :=
  Paused root (s.irq.inService i) (s.cpus i).arch ∧ Bound [x] s.memory

private theorem memory_cpu {q : Platform} {m : Memory.MemoryModel}
    {a b : Memory.State q m} {l : Label} (h : Memory.Step q m a l b) : b.cpus = a.cpus := by
  cases h <;> try rfl
  split
  · rfl
  · unfold Memory.issue
    split <;> rfl

theorem interval_step {x : Slice} {root : State} {l : Label}
    (inv : Invariant x i root s) (h : (interval p k x).step s l t) :
    Invariant x i root t := by
  obtain ⟨stack, bound⟩ := inv
  rcases h with irq | ⟨mem, fixed⟩
  · refine ⟨?_, (memory_frame irq).1.symm ▸ bound⟩
    cases irq with
    | raise => exact stack
    | @deliverIRQ j _ v _ =>
      by_cases e : i = j
      · subst j
        simp only [deliver, switch, ↓reduceIte]
        exact ⟨_, k.gate v _, stack, rfl, rfl⟩
      · simpa only [deliver, switch, e, ↓reduceIte] using stack
    | returnIRQ j v vs _ top =>
      by_cases e : i = j
      · subst j
        rw [top] at stack
        simp only [switch, ↓reduceIte]
        exact resume stack
      · simpa only [switch, e, ↓reduceIte] using stack
  · exact ⟨by rw [memory_cpu mem, Memory.irq_frame mem]; exact stack, fixed⟩

def pop (dst : GPR) (n : Nat) : Insn := .user ⟨.pop .q (.reg dst), n⟩

/-- Include both availability and uniqueness at this CPU. The result records
the actual stack write, not an identity claim for the entire memory. -/
def Captured (x : Slice) (i : CpuId) (a : State) (dst : GPR) (s : System p k) : Prop :=
  let b : State := (s.cpus i).arch
  let op := pop dst x.bytes.length
  let z := (effect op i b).2
  (∀ u, fromBytes [x] s.memory b.isa.rip.toNat u ↔ u = op) ∧
  (Binary.machine (platform (base p k)) (fromBytes [x])).step s .tau
    (replaceCpu s i { s.cpus i with arch := z }) ∧
  z.isa.regs.get dst = savedFlags a ∧ (z.isa.regs.get dst)[9] = irqEnabled a ∧
  z.isa.regs.get .rsp = a.isa.regs.get .rsp ∧ z.isa.mem = (pushfq a).isa.mem ∧
  z.isa.stopped = false ∧ Arch.X86.deliverable z = irqEnabled a

theorem capture {x : Slice} {dst : GPR} {a : State}
    (dec : decode x.bytes = some (pop dst x.bytes.length)) (ne : dst ≠ .rsp)
    (rip : (pushfq a).isa.rip.toNat = x.pc) (live : a.isa.stopped = false)
    (inv : Invariant x i (pushfq a) s) (empty : s.irq.inService i = []) :
    Captured x i a dst s := by
  obtain ⟨stack, bytes⟩ := inv
  rw [empty] at stack
  change ((s.cpus i).arch : State).isa = (pushfq a).isa ∧ irqEnabled (s.cpus i).arch = _ at stack
  have sel : ∀ u, fromBytes [x] s.memory ((s.cpus i).arch : State).isa.rip.toNat u ↔
      u = pop dst x.bytes.length := by
    intro u
    simp [fromBytes, stack.1, rip, bytes x (by simp), dec, eq_comm]
  have running : ((s.cpus i).arch : State).isa.stopped = false := by
    rw [stack.1]
    exact live
  refine ⟨sel, ⟨i, _, (sel _).mpr rfl, ⟨running, by simp [pop]⟩, rfl, rfl⟩, ?_⟩
  have ok := Arch.X86.saveFlags a dst x.bytes.length live ne
  have saved : (savedFlags a)[9] = irqEnabled a := by
    simp [savedFlags, Arch.X86.flags_if]
  simp only [pop, effect, Arch.X86.retire, Arch.X86.deliverable, stack.1]
  exact ⟨ok.1, (congrArg (fun v : BitVec 64 => v[9]) ok.1).trans saved,
    ok.2.1, ok.2.2.1, ok.2.2.2, by simp only [Bool.not_false, Bool.and_true]; exact stack.2⟩

/-- The trace alone reconstructs every suspension, including nested returns.
A memory event or a remote delivery cannot consume a local frame. -/
theorem reconstruct {x : Slice} {tr : Trace} (run : Steps (interval p k x) s tr t)
    (i : CpuId) : tr.foldlM (track i) (s.irq.inService i) = some (t.irq.inService i) := by
  induction run with
  | refl => rfl
  | @step u v _ l _ edge _ ih =>
    have next : track i (u.irq.inService i) l = some (v.irq.inService i) := by
      rcases edge with irq | ⟨mem, _⟩
      · cases irq with
        | raise => rfl
        | @deliverIRQ j _ _ _ =>
          by_cases e : i = j <;> simp [track, deliver, switch, e, Ne.symm]
        | returnIRQ j _ _ _ top =>
          by_cases e : i = j
          · subst j; simp [track, top, switch]
          · simp [track, switch, e, Ne.symm e]
      · obtain ⟨same, skip⟩ := Memory.controller_frame mem
        rw [skip, same]
    simpa only [List.foldlM_cons, next, Option.bind_eq_bind, Option.bind_some] using ih

def contract (p : Platform) (k : Context) (x : Slice) (i : CpuId) (a : State) (dst : GPR) :
    Contract (world p k) where
  pre s := s.irq.inService i = [] ∧ Invariant x i (pushfq a) s
  post s := s.irq.inService i = [] → Captured x i a dst s
  rely _ _ := True
  guarantee _ t := Invariant x i (pushfq a) t
  traceSafe tr := (tr.foldlM (track i) []).isSome

theorem satisfied {x : Slice} {dst : GPR} {a : State}
    (dec : decode x.bytes = some (pop dst x.bytes.length)) (ne : dst ≠ .rsp)
    (rip : (pushfq a).isa.rip.toNat = x.pc) (live : a.isa.stopped = false)
    (empty : s.irq.inService i = []) (start : Invariant x i (pushfq a) s) :
    ContractSatisfied (interval p k x) s (contract p k x i a dst) := by
  have inv := Reachable.invariant_induction (M := interval p k x)
    (Inv := Invariant x i (pushfq a)) start (fun _ _ _ => interval_step)
  refine ⟨⟨empty, start⟩, fun u _ _ path step => interval_step (inv u path) step,
    fun u path => capture dec ne rip live (inv u path), ?_⟩
  intro tr t run
  have trace := reconstruct run i
  rw [empty] at trace
  exact Option.isSome_iff_exists.mpr ⟨_, trace⟩

/-- Decode the first instruction directly at RIP. It uses the architectural
PUSHFQ rule, which is separate from the ordinary scalar decoder. -/
def push (p : Platform) (k : Context) (i : CpuId) : MachineSemantics (world p k) where
  step s l t :=
    let a : State := (s.cpus i).arch
    a.isa.stopped = false ∧ s.memory (UInt64.ofNat a.isa.rip.toNat) = 0x9c ∧
    l = .tau ∧ t = replaceCpu s i { s.cpus i with arch := pushfq a }

def destination (bs : List UInt8) : Option GPR :=
  match decode bs with
  | some (.user ⟨.pop .q (.reg dst false), n⟩) =>
    if dst ≠ .rsp ∧ n = bs.length then some dst else none
  | _ => none

theorem destination_sound {bs : List UInt8} {dst : GPR}
    (ok : destination bs = some dst) :
    decode bs = some (pop dst bs.length) ∧ dst ≠ .rsp := by
  unfold destination at ok
  split at ok
  · split at ok <;> simp_all [pop]
  · contradiction

def check (f : File) (r : Artifact.Mapping) (pc idx : Nat) (bs : List UInt8) : Bool :=
  decide (r.base ≤ pc ∧ pc + (bs.length + 1) ≤ r.base + r.len ∧
    pc + 1 < 2^64 ∧ pc + (bs.length + 1) ≤ 2^64) &&
  (f.slice (r.off + (pc - r.base)) (bs.length + 1) == 0x9c :: bs) &&
  (destination bs).map (fun d => d.index.val) == some idx

def executable (f : File) : Bool :=
  f.field 16 2 == some 2 && f.field 18 2 == some 62 && f.field 20 4 == some 1

open Solver.Machine.Relocation (Fix admissible avoids patch sealedByte_untouched avoids_sound)

def region (pc n a : Nat) : Bool := decide (pc ≤ a ∧ a < pc + n)

/-- Relocations outside the two instructions may change arbitrary data,
including pointers. Only the fetched interval needs to agree. -/
theorem fetch_patched {img : Image.Image} {fs : List Fix} {pc n : Nat}
    (ok : admissible img fs = true) (clear : avoids (region pc n) fs = true)
    (fits : pc + n ≤ 2^64) (before : PhysicalMemory) :
    Image.fetch (Image.load (patch img fs) before) pc n =
      Image.fetch (Image.load img before) pc n := by
  have eq := sealedByte_untouched ok (avoids_sound clear)
  suffices aux : ∀ a k, pc ≤ a → a + k ≤ pc + n →
      Image.fetch (Image.load (patch img fs) before) a k =
        Image.fetch (Image.load img before) a k from aux pc n (by omega) (by omega)
  intro a k
  induction k generalizing a with
  | zero => intros; rfl
  | succ k ih =>
    intro lo hi
    have small : (UInt64.ofNat a).toNat = a := by
      simp [Nat.mod_eq_of_lt (show a < 2^64 by omega)]
    have atByte := eq a
    have kept : region pc n a = true := decide_eq_true (by omega)
    simp only [Image.sealedByte, kept, ↓reduceIte] at atByte
    rw [Image.fetch, Image.fetch, ih (a + 1) (by omega) (by omega)]
    simp only [Image.load, small]
    cases left : Image.find (patch img fs) a <;> cases right : Image.find img a <;>
      simp_all only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq]

def Runs (x : Slice) (dst : GPR) (pc : Nat) (img : Image.Image) : Prop :=
    ∀ (q : Platform) (cfg : Context) (s : System q cfg) (j : CpuId),
      let a : State := (s.cpus j).arch
      a.isa.rip.toNat = pc → a.isa.stopped = false → s.irq.inService j = [] →
      ∃ u, (push q cfg j).step { s with memory := Image.load img s.memory } .tau u ∧
        ContractSatisfied (interval q cfg x) u (contract q cfg x j a dst)

def Closed (f : File) (pc idx : Nat) (bs : List UInt8) : Prop :=
  let x : Slice := ⟨pc + 1, bs⟩
  executable f = true ∧ ∃ img, ∃ dst : GPR, Image.parse f.bytes false = some img ∧
    (∃ r : Artifact.Mapping, r.ok f ∧ r.segment f ∈ img.segments ∧
      r.base ≤ pc ∧ pc + (bs.length + 1) ≤ r.base + r.len) ∧
    (∀ before, Image.fetch (Image.load img before) pc (bs.length + 1) = 0x9c :: bs) ∧
    dst.index.val = idx ∧ dst ≠ GPR.rsp ∧
    lift [x] = some [(pc + 1, pop dst bs.length)] ∧
    (∀ q, Nonempty (ForwardSim (Binary.machine q (fromBytes [x]))
      (Binary.machine q (fromGraph [(pc + 1, pop dst bs.length)])) some)) ∧
    Runs x dst pc img ∧
    ∀ fs, admissible img fs = true → avoids (region pc (bs.length + 1)) fs = true →
      Runs x dst pc (patch img fs)

theorem verified {f : File} {r : Artifact.Mapping} {pc idx : Nat} {bs : List UInt8}
    {img : Image.Image} (parsed : Image.parse f.bytes false = some img)
    (arch : executable f = true) (valid : r.ok f) (member : r.segment f ∈ img.segments)
    (ok : check f r pc idx bs = true) : Closed f pc idx bs := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨lo, hi, fits, last⟩, bytes⟩, found⟩ := ok
  obtain ⟨dst, hd, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨dec, ne⟩ := destination_sound hd
  let x : Slice := ⟨pc + 1, bs⟩
  have lifted : lift [x] = some [(pc + 1, pop dst bs.length)] := by
    have bound : pc + 1 + bs.length ≤ 2^64 := by omega
    simp [lift, x, bound, dec, guard]
  have loaded : ∀ before, Image.fetch (Image.load img before) pc (bs.length + 1) = 0x9c :: bs :=
    fun before => (fetch_slice valid member
      (Image.load_loaded (Image.parse_check parsed) before) lo hi).trans bytes
  refine ⟨arch, img, dst, parsed, ⟨r, valid, member, lo, hi⟩, loaded, rfl, ne, lifted,
    fun q => ⟨Binary.simulation q lifted⟩, ?_⟩
  suffices run : ∀ image, (∀ before, Image.fetch (Image.load image before) pc
      (bs.length + 1) = 0x9c :: bs) → Runs x dst pc image by
    exact ⟨run img loaded, fun fs validFs clear => run _ fun before =>
      (fetch_patched validFs clear last before).trans (loaded before)⟩
  intro image installed q cfg a j cpu rip live empty
  have raw := installed a.memory
  rw [Image.fetch, List.cons.injEq] at raw
  have next : (pushfq cpu).isa.rip.toNat = x.pc := by
    change (cpu.isa.rip + 1).toNat = pc + 1
    simp [BitVec.toNat_add, rip, Nat.mod_eq_of_lt fits]
  refine ⟨_, ⟨live, ?_, rfl, rfl⟩, satisfied (x := x) dec ne next live empty ?_⟩
  · change Image.load image a.memory (UInt64.ofNat cpu.isa.rip.toNat) = 0x9c
    rw [rip, raw.1]
  · constructor
    · simp only [replaceCpu, empty, ↓reduceIte]
      exact ⟨rfl, rfl⟩
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      exact raw.2

end Solver.Machine.Interrupt.Save
