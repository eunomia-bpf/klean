import Solver.Certificate.LinkedStep
import Solver.Certificate.LoadMap

/-! From a loaded function entry to its first conditional jump. Neither
successor needs to belong to the prefix. No instruction there is executed. -/
namespace Solver.EndToEnd.LinkedBranch
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 Solver.Certificate.LinkedFlow X86

/-- The ordered pair is (fall-through, taken). Reconstruct each operation
from its classification so no operand or instruction form is lost. -/
def route (pc : Val) : Graph → Option (Nat × Nat)
  | (addr, .user ⟨op, n⟩) :: rest =>
    let next := pc + BitVec.ofNat 64 n
    if addr = pc.toNat then
      match classify op with
      | some (.plain d s) =>
        if op = s.op d ∧ op.lockIllegal = false ∧ s.valid = true ∧ d ≠ .rsp then
          route next rest
        else none
      | some (.branch cc k) =>
        if op = .jcc cc k ∧ rest = [] ∧ canonical next = true ∧ canonical (next + k) = true then
          some (next.toNat, (next + k).toNat)
        else none
      | _ => none
    else none
  | _ => none

inductive Checked : Val → Graph → Nat × Nat → Prop
  | scalar {pc : Val} {n : Nat} {d : GPR} {s : Scalar} {rest ends} :
      (s.op d).lockIllegal = false → s.valid = true → d ≠ .rsp →
      Checked (pc + BitVec.ofNat 64 n) rest ends →
      Checked pc ((pc.toNat, .user ⟨s.op d, n⟩) :: rest) ends
  | branch {pc : Val} {n : Nat} {cc : Cc} {k : Val} :
      canonical (pc + BitVec.ofNat 64 n) = true →
      canonical (pc + BitVec.ofNat 64 n + k) = true →
      Checked pc [(pc.toNat, .user ⟨.jcc cc k, n⟩)]
        ((pc + BitVec.ofNat 64 n).toNat, (pc + BitVec.ofNat 64 n + k).toNat)

theorem route_sound {pc : Val} {g : Graph} {ends} (ok : route pc g = some ends) :
    Checked pc g ends := by
  induction g generalizing pc with
  | nil => contradiction
  | cons head rest ih =>
    obtain ⟨addr, op⟩ := head
    cases op with
    | trap => contradiction
    | user u =>
      obtain ⟨op, n⟩ := u
      rw [route] at ok
      split at ok <;> try contradiction
      subst addr
      split at ok <;> try contradiction
      · split at ok <;> try contradiction
        rename_i h
        obtain ⟨rfl, legal, valid, ne⟩ := h
        exact .scalar legal valid ne (ih ok)
      · split at ok <;> try contradiction
        rename_i h
        obtain ⟨rfl, rfl, fall, taken⟩ := h
        cases ok
        exact .branch fall taken

def Frame (a b : Cpu) : Prop := b.mem = a.mem ∧ b.regs.get .rsp = a.regs.get .rsp

theorem branch_step (c : Cpu) (cc : Cc) (k : Val) (n : Nat) (live : c.stopped = false)
    (canon : canonical (c.rip + BitVec.ofNat 64 n + k) = true) :
    let next := c.rip + BitVec.ofNat 64 n
    let b := X86.step ⟨.jcc cc k, n⟩ c
    Frame c b ∧ b.stopped = false ∧ (b.rip = next ∨ b.rip = next + k) := by
  have legal : (Op.jcc cc k).lockIllegal = false := rfl
  simp only [X86.step, live, legal, Bool.false_eq_true, ite_false, Cpu.setRipChecked, canon, ite_true]
  split
  · exact ⟨⟨rfl, rfl⟩, live, .inr rfl⟩
  · exact ⟨⟨rfl, rfl⟩, live, .inl rfl⟩

variable {pc : Val} {g : Graph} {ends : Nat × Nat}

theorem Checked.execution (h : Checked pc g ends) (i : CpuId) (a : State)
    (rip : a.isa.rip = pc) (live : a.isa.stopped = false)
    {all : Graph} (sub : g ⊆ all) :
    ∃ b, Path all i a (List.replicate g.length .tau) b ∧ Frame a.isa b.isa ∧
      b.isa.stopped = false ∧ (b.isa.rip.toNat = ends.1 ∨ b.isa.rip.toNat = ends.2) := by
  induction h generalizing a with
  | @scalar pc n d s rest ends legal valid ne _ ih =>
    subst pc
    obtain ⟨mem, next, alive, sp⟩ := scalar_frame d s n _ live legal valid
    obtain ⟨b, path, frame, last⟩ := ih (retire a (X86.step ⟨s.op d, n⟩ a.isa))
      next alive (fun _ mem => sub (List.mem_cons_of_mem _ mem))
    rw [List.length_cons, List.replicate_succ]
    exact ⟨b, .next (op := .user ⟨s.op d, n⟩) (sub (List.mem_cons_self ..))
      ⟨live, by simp⟩ rfl path, ⟨frame.1.trans mem, frame.2.trans (sp ne)⟩, last⟩
  | @branch pc n cc k _ taken =>
    subst pc
    obtain ⟨frame, alive, either⟩ := branch_step _ cc k n live taken
    exact ⟨retire a (X86.step ⟨.jcc cc k, n⟩ a.isa),
      .next (op := .user ⟨.jcc cc k, n⟩) (sub (List.mem_cons_self ..))
        ⟨live, by simp⟩ rfl (.done _), frame, alive,
      either.imp (congrArg BitVec.toNat) (congrArg BitVec.toNat)⟩

theorem Checked.frame (h : Checked pc g ends) (i : CpuId) (a : State) {op : Insn}
    (hit : (a.isa.rip.toNat, op) ∈ g) (live : a.isa.stopped = false) :
    Frame a.isa (effect op i a).2.isa := by
  induction h with
  | @scalar pc n d s rest ends legal valid ne _ ih =>
    rcases List.mem_cons.mp hit with eq | tail
    · cases (Prod.mk.inj eq).2
      obtain ⟨mem, _, _, sp⟩ := scalar_frame d s n _ live legal valid
      exact ⟨mem, sp ne⟩
    · exact ih tail
  | @branch pc n cc k _ taken =>
    obtain ⟨addr, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hit)
    rw [← BitVec.eq_of_toNat_eq addr] at taken
    exact (branch_step _ cc k n live taken).1

def contract (p : Platform) : Contract (platform p) where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s t := t.memory = s.memory ∧ ∀ i, Frame (s.cpus i).arch.isa (t.cpus i).arch.isa
  traceSafe _ := True

theorem Checked.verified (h : Checked pc g ends) {code : List Slice}
    (lifted : lift code = some g) (p : Platform) (s : MachineState (platform p))
    (bound : Bound code s.memory) :
    ContractSatisfied (machine p (fromBytes code)) s (contract p) := by
  apply Solver.Binary.verified lifted bound
  refine checked_execution trivial (fun _ _ => trivial) (fun _ => trivial) ?_
  rintro u l t _ ⟨i, op, hit, live, _, rfl⟩
  refine ⟨trivial, rfl, fun j => ?_⟩
  by_cases e : j = i
  · subst j
    simp only [replaceCpu, ↓reduceIte]
    exact h.frame i _ hit live.1
  · simp [replaceCpu, e, Frame]

structure Row where
  table : Nat
  symbol : Nat
  pc : Nat
  extent : Nat
  body : Control.Body
  ends : Nat × Nat

def inspect (f : File) (text : Mapping) (r : Row) : Bool :=
  let n := r.body.flatten.length
  decide (text.base ≤ r.pc ∧ r.pc + n ≤ text.base + text.len ∧ n ≤ r.extent) &&
    f.function r.table r.symbol r.pc r.extent &&
    f.slice (text.off + (r.pc - text.base)) n == r.body.flatten &&
    (lift (layout r.pc r.body)).any fun graph =>
      decide (route (BitVec.ofNat 64 r.pc) graph = some r.ends)

def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  let code := layout r.pc r.body
  let start := BitVec.ofNat 64 r.pc
  parse f.bytes false = some img ∧ f.function r.table r.symbol r.pc r.extent = true ∧
  r.body.flatten.length ≤ r.extent ∧
  ∃ graph, lift code = some graph ∧ Checked start graph r.ends ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before →
      ContractSatisfied (machine p (fromBytes code)) s (contract p) ∧
      ∀ i, let a : State := (s.cpus i).arch
        a.isa.rip = start → a.isa.stopped = false →
        ∃ t, Steps (machine p (fromBytes code)) s (List.replicate graph.length .tau) t ∧
          let b : State := (t.cpus i).arch
          Frame a.isa b.isa ∧ b.isa.stopped = false ∧
          (b.isa.rip.toNat = r.ends.1 ∨ b.isa.rip.toNat = r.ends.2)

theorem replay {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspect f text r = true) :
    Receipt f img r := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨lo, hi, size⟩, sym⟩, bytes⟩, graph, lifted, ends⟩ := ok
  have checked := route_sound ends
  refine ⟨parsed, sym, size, graph, lifted, checked, ?_⟩
  intro before p s loaded
  have bound : Bound (layout r.pc r.body) s.memory := by
    rw [loaded]
    obtain ⟨_, same, bound⟩ := installed (xs := r.body) parsed valid mem ⟨lo, hi⟩ bytes rfl
    cases Option.some.inj (same.symm.trans parsed)
    exact bound before
  refine ⟨checked.verified lifted p s bound, ?_⟩
  intro i a rip live
  obtain ⟨b, path, final⟩ := checked.execution i a rip live (List.Subset.refl graph)
  obtain ⟨t, steps, last⟩ := path.steps lifted s bound rfl
  exact ⟨t, steps, by rw [last]; exact final⟩

end Solver.EndToEnd.LinkedBranch
