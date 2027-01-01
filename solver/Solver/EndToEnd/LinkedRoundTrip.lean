import Solver.Certificate.LinkedStep
import Solver.Certificate.LoadMap

/-! A direct CALL, a straight-line scalar leaf ending in RET, and the
instruction fetched at the restored RIP. As in Binary.BlockLift, physical
instruction text is immutable and the CPU uses a total virtual data store. -/
namespace Solver.EndToEnd.LinkedRoundTrip
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 _root_.X86
open Solver.Certificate

structure Leaf where
  table : Nat
  slot : Nat
  base : Nat
  size : Nat
  body : List Slice

structure Site where
  call : Slice
  next : Slice

def checkBody (stop : Nat) (pc : Nat) : List Slice → Bool
  | [] => false
  | b :: bs =>
    let next := pc + b.bytes.length
    b.pc == pc && decide (next < 2^64) &&
      match LinkedFlow.decode b.bytes with
      | some .ret => bs.isEmpty && next == stop
      | some (.plain d op) => op.valid && decide (d ≠ .rsp) && checkBody stop next bs
      | _ => false

def backed (f : File) (r : Mapping) (b : Slice) : Bool :=
  decide (r.base ≤ b.pc ∧ b.pc + b.bytes.length ≤ r.base + r.len) &&
  f.slice (r.off + (b.pc - r.base)) b.bytes.length == b.bytes

def Leaf.inspect (f : File) (r : Mapping) (x : Leaf) : Bool :=
  f.function x.table x.slot x.base x.size && x.body.all (backed f r) &&
    checkBody (x.base + x.size) x.base x.body

def Site.code (x : Leaf) (y : Site) := y.call :: y.next :: x.body

def Site.resume (y : Site) : Val :=
  BitVec.ofNat 64 y.call.pc + BitVec.ofNat 64 y.call.bytes.length

def Site.inspect (f : File) (r : Mapping) (x : Leaf) (y : Site) : Bool :=
  backed f r y.call && backed f r y.next && (lift (y.code x)).isSome &&
  (decode y.next.bytes).isSome && canonical y.resume && y.resume.toNat == y.next.pc &&
  match LinkedFlow.decode y.call.bytes with
  | some (.call d) => canonical (y.resume + d) && (y.resume + d).toNat == x.base
  | _ => false

variable {p : Platform} {code : List Slice} {i : CpuId}

abbrev cpu (s : MachineState (platform p)) (j : CpuId) : Cpu :=
  ((s.cpus j).arch : State).isa

theorem issue {b : Slice} {s : MachineState (platform p)} {a : LinkedFlow.Action}
    (bound : Bound code s.memory) (member : b ∈ code)
    (rip : (cpu s i).rip.toNat = b.pc) (live : (cpu s i).stopped = false)
    (dec : LinkedFlow.decode b.bytes = some a) :
    ∃ t, (machine p (fromBytes code)).step s .tau t ∧ t.memory = s.memory ∧
      cpu t i = X86.step ⟨a.op, b.bytes.length⟩ (cpu s i) := by
  let u : Instr := ⟨a.op, b.bytes.length⟩
  let t := replaceCpu s i { s.cpus i with arch := retire (s.cpus i).arch (X86.step u (cpu s i)) }
  refine ⟨t, ⟨i, .user u, ⟨b, member, rip.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩,
    rfl, by simp [t, replaceCpu, cpu, retire, u]⟩
  rw [bound _ member]
  exact (decodeAs_exact dec).1

theorem leafReturn {s : MachineState (platform p)} {pc stop : Nat} {body : List Slice}
    (bound : Bound code s.memory) (sub : body ⊆ code)
    (ok : checkBody stop pc body = true) (rip : (cpu s i).rip.toNat = pc)
    (live : (cpu s i).stopped = false) (valid : canonical (LinkedFlow.saved (cpu s i)) = true) :
    ∃ t, Steps (machine p (fromBytes code)) s (List.replicate body.length .tau) t ∧
      t.memory = s.memory ∧ (cpu t i).stopped = false ∧
      (cpu t i).rip = LinkedFlow.saved (cpu s i) ∧
      (cpu t i).regs.get .rsp = (cpu s i).regs.get .rsp + 8 ∧ (cpu t i).mem = (cpu s i).mem := by
  induction body generalizing s pc with
  | nil => contradiction
  | cons b bs ih =>
    simp only [checkBody, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨addr, small⟩, ok⟩ := ok
    split at ok <;> try contradiction
    next dec =>
      have empty := (Bool.and_eq_true_iff.mp ok).1
      simp only [List.isEmpty_iff] at empty
      subst bs
      obtain ⟨t, step, mem, eq⟩ := issue bound (sub List.mem_cons_self) (rip.trans addr.symm) live dec
      refine ⟨t, Steps.single step, mem, ?_⟩
      unfold LinkedFlow.saved at valid
      rw [eq]
      simp only [LinkedFlow.Action.op, X86.step, live, valid, ↓reduceIte]
      exact ⟨live, rfl, rfl, rfl⟩
    next d op dec =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨safe, ne⟩, tail⟩ := ok
      obtain ⟨u, step, text, eq⟩ := issue bound (sub List.mem_cons_self) (rip.trans addr.symm) live dec
      have frame := LinkedFlow.scalar_frame d op b.bytes.length (cpu s i) live
        (LinkedFlow.legal_decode dec) safe
      change cpu u i = X86.step ⟨op.op d, b.bytes.length⟩ (cpu s i) at eq
      dsimp only at frame
      rw [← eq] at frame
      obtain ⟨mem, next, alive, sp⟩ := frame
      have hit : (cpu u i).rip.toNat = pc + b.bytes.length := by
        rw [next, BitVec.toNat_add, rip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b.bytes.length < 2^64 by omega),
          Nat.mod_eq_of_lt small]
      have saved : LinkedFlow.saved (cpu u i) = LinkedFlow.saved (cpu s i) := by
        simp only [LinkedFlow.saved, Cpu.readMem, mem, sp ne]
      obtain ⟨t, steps, ram, after, ret, rsp, store⟩ := ih (text.symm ▸ bound)
        (fun _ h => sub (List.mem_cons_of_mem _ h)) tail hit alive (by rw [saved]; exact valid)
      rw [List.length_cons, List.replicate_succ]
      exact ⟨t, .step step steps, ram.trans text, after, ret.trans saved, by rw [rsp, sp ne],
        store.trans mem⟩

def Resumes (x : Leaf) (y : Site) (g : Graph) (s : MachineState (platform p)) : Prop :=
  ∀ i, (cpu s i).rip.toNat = y.call.pc → (cpu s i).stopped = false →
    ∃ t, let tr := Label.tau :: List.replicate x.body.length Label.tau
         Steps (machine p (fromBytes (y.code x))) s tr t ∧
         Steps (machine p (fromGraph g)) s tr t ∧
         (cpu t i).stopped = false ∧ (cpu t i).rip = y.resume ∧
         (cpu t i).regs.get .rsp = (cpu s i).regs.get .rsp ∧
         (cpu t i).mem = ((cpu s i).push .q y.resume).mem ∧
         fetch t.memory (cpu t i).rip.toNat y.next.bytes.length = y.next.bytes ∧
         (decode (fetch t.memory (cpu t i).rip.toNat y.next.bytes.length)).isSome = true

theorem roundTrip {x : Leaf} {y : Site} {g : Graph} {s : MachineState (platform p)} {d : Val}
    (lifted : lift (y.code x) = some g) (bound : Bound (y.code x) s.memory)
    (ok : checkBody (x.base + x.size) x.base x.body = true)
    (call : LinkedFlow.decode y.call.bytes = some (.call d))
    (canon : canonical (y.resume + d) = true) (target : (y.resume + d).toNat = x.base)
    (valid : canonical y.resume = true) (addr : y.resume.toNat = y.next.pc)
    (dec : (decode y.next.bytes).isSome = true) : Resumes x y g s := by
  intro i rip live
  obtain ⟨u, step, mem, eq⟩ := issue bound List.mem_cons_self rip live call
  have nr : (cpu s i).rip + BitVec.ofNat 64 y.call.bytes.length = y.resume := by
    simp [Site.resume, ← rip]
  have pushed : cpu u i = ((cpu s i).push .q y.resume).setRip (y.resume + d) := by
    rw [eq]
    simp only [LinkedFlow.Action.op, X86.step, live, nr, canon, ↓reduceIte]
    rfl
  have saved : LinkedFlow.saved (cpu u i) = y.resume := by
    simp [pushed, LinkedFlow.saved, Cpu.push, Cpu.readMem, Cpu.writeMem, Cpu.setReg,
      Value.writeView, readBack]
  have sub : x.body ⊆ y.code x := fun _ h =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  obtain ⟨t, path, ram, alive, ret, rsp, store⟩ := leafReturn (i := i) (mem.symm ▸ bound)
    sub ok (by rw [pushed, Cpu.setRip_rip, target]) (by rw [pushed]; exact live)
    (by rw [saved]; exact valid)
  have trace := Steps.step step path
  obtain ⟨_, graph, rfl, _⟩ := replay_steps (simulation p lifted) trace (s₂ := s) ⟨rfl, bound⟩
  have resume := ret.trans saved
  have hit : fetch t.memory (cpu t i).rip.toNat y.next.bytes.length = y.next.bytes := by
    rw [ram, mem, resume, addr]
    exact bound _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨t, trace, graph, alive, resume, ?_, by rw [store, pushed]; rfl, hit, by rw [hit, dec]⟩
  rw [rsp, pushed]
  change (cpu s i).regs.get .rsp - 8 + 8 = _
  exact BitVec.sub_add_cancel _ _

/-- The round trip remains available whenever a live CPU reaches this
site. Every byte step, even outside the chosen path, has a graph step. -/
def contract (p : Platform) (x : Leaf) (y : Site) (g : Graph) : Contract (platform p) where
  pre s := Bound (y.code x) s.memory
  post s := Resumes x y g s
  rely _ _ := True
  guarantee s t := t.memory = s.memory ∧ ∃ l, (machine p (fromGraph g)).step s l t
  traceSafe _ := True

theorem verified {x : Leaf} {y : Site} {g : Graph} {s : MachineState (platform p)}
    (lifted : lift (y.code x) = some g) (bound : Bound (y.code x) s.memory)
    (path : ∀ u : MachineState (platform p), Bound (y.code x) u.memory → Resumes x y g u) :
    ContractSatisfied (machine p (fromBytes (y.code x))) s (contract p x y g) := by
  refine checked_execution bound path (fun _ => trivial) ?_
  intro u l t checked step
  have mem := text_preserved step
  have keep : Bound (y.code x) t.memory := by rw [mem]; exact checked
  exact ⟨keep, mem, l, (step_iff lifted checked).mp step⟩

def Receipt (f : File) (img : Image) (x : Leaf) (y : Site) : Prop :=
  parse f.bytes false = some img ∧ f.function x.table x.slot x.base x.size = true ∧
  checkBody (x.base + x.size) x.base x.body = true ∧
  (∃ d, decode y.call.bytes = some (.user ⟨.call (.rel d), y.call.bytes.length⟩) ∧
    (y.resume + d).toNat = x.base) ∧ y.resume.toNat = y.next.pc ∧
  ∃ g, lift (y.code x) = some g ∧ ∀ prior, let m := load img prior
    Bound (y.code x) m ∧ ∀ (p : Platform) (s : MachineState (platform p)),
      s.memory = m → ContractSatisfied (machine p (fromBytes (y.code x))) s (contract p x y g)

theorem batch {f : File} {img : Image} {dst src : Mapping} {x : Leaf} {sites : List Site}
    (parsed : parse f.bytes false = some img)
    (dv : dst.ok f) (dm : dst.segment f ∈ img.segments)
    (sv : src.ok f) (sm : src.segment f ∈ img.segments)
    (leaf : x.inspect f dst = true)
    (all : sites.all (Site.inspect f src x) = true) :
    ∀ y ∈ sites, Receipt f img x y := by
  intro y hy
  have ok := List.all_eq_true.mp all _ hy
  simp only [Leaf.inspect, Bool.and_eq_true] at leaf
  obtain ⟨⟨sym, chunks⟩, body⟩ := leaf
  simp only [Site.inspect, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, graph⟩, dec⟩, valid⟩, addr⟩, dest⟩ := ok
  obtain ⟨g, lifted⟩ := Option.isSome_iff_exists.mp graph
  split at dest <;> try contradiction
  next d call =>
    simp only [Bool.and_eq_true, beq_iff_eq] at dest
    refine ⟨parsed, sym, body, ⟨d, (decodeAs_exact call).1, dest.2⟩, addr, g, lifted, fun prior => ?_⟩
    have loaded := load_loaded (parse_check parsed) prior
    have hit {r : Mapping} (v : r.ok f) (mem : r.segment f ∈ img.segments)
        (z : Slice) (h : backed f r z = true) :
        fetch (load img prior) z.pc z.bytes.length = z.bytes := by
      simp only [backed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact (fetch_slice v mem loaded h.1.1 h.1.2).trans h.2
    have bound : Bound (y.code x) (load img prior) := by
      intro z hz
      simp only [Site.code, List.mem_cons] at hz
      rcases hz with rfl | rfl | h
      · exact hit sv sm _ a
      · exact hit sv sm _ b
      · exact hit dv dm _ (List.all_eq_true.mp chunks _ h)
    refine ⟨bound, fun p s text => verified lifted (text.symm ▸ bound) ?_⟩
    exact fun _ h => roundTrip lifted h body call dest.1 dest.2 valid addr dec

end Solver.EndToEnd.LinkedRoundTrip
