import Solver.Certificate.LinkedStep
import Solver.Isa.Jit.Elf
import Solver.Machine.Relocation
import Solver.ThirdParty.EDSL.ELF.Format

/-! Straight-line x86-64 regions on a sequential instruction port. The
decoder consumes the actual fetch at RIP. There is no candidate table in
the transition relation. A RET ends the invocation, including a faulting
return. The data port is the ISA memory, independent of the code mapping. -/
namespace Solver.Certificate.LinkedLeaf
open Solver.Core Solver.Machine.Image X86

/-- A fall-through action carries exactly the side conditions required by
the scalar frame proof shared with the graph checker. -/
structure Scalar where
  dst : GPR
  body : LinkedFlow.Scalar
  legal : (body.op dst).lockIllegal = false
  valid : body.valid = true

def Scalar.op (i : Scalar) : Op := i.body.op i.dst

/-- Select the first complete instruction before asking whether it belongs
to the leaf fragment. In particular a store or branch ends the search. -/
private def first (bs : List UInt8) : Option (Solver.Binary.Insn × Nat) :=
  (List.range 15).findSome? fun k =>
    (Solver.Binary.decode (bs.take (k+1))).map (·, k+1)

/-- The outer option rejects unsupported instructions. The inner option
distinguishes a near return from scalar fall-through. -/
def decode (bs : List UInt8) : Option (Option Scalar × Nat) := do
  guard (bs.length == 15)
  let (.user ins, n) ← first bs | none
  if ins = ⟨.ret, n⟩ then return (none, n)
  let some (.plain d i) := LinkedFlow.classify ins.op | none
  if h : ins = ⟨i.op d, n⟩ ∧ (i.op d).lockIllegal = false ∧ i.valid = true then
    return (some ⟨d, i, h.2.1, h.2.2⟩, n)
  none

private theorem first_exact {bs : List UInt8} {i : Solver.Binary.Insn} {n : Nat}
    (ok : first bs = some (i, n)) :
    0 < n ∧ n ≤ 15 ∧ Solver.Binary.decode (bs.take n) = some i := by
  obtain ⟨pre, k, post, eq, hit, _⟩ := List.findSome?_eq_some_iff.mp ok
  have small := List.mem_range.mp (show k ∈ List.range 15 by simp [eq])
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hit
  obtain ⟨_, dec, rfl, rfl⟩ := hit
  exact ⟨by omega, small, dec⟩

/-- Every accepted fetch, including the final RET, has the same operation
and length in the exact-slice decoder. -/
theorem decode_exact {bs : List UInt8} {op : Option Scalar} {n : Nat}
    (ok : decode bs = some (op, n)) :
    0 < n ∧ n ≤ 15 ∧ Solver.Binary.decode (bs.take n) =
      some (.user ⟨op.elim Op.ret Scalar.op, n⟩) := by
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, ⟨ins, k⟩, hit, ok⟩ := ok
  obtain ⟨pos, small, exactSlice⟩ := first_exact hit
  cases ins with
  | trap => contradiction
  | user ins =>
    simp only [pure] at ok
    split at ok
    · next ret =>
      obtain ⟨rfl, rfl⟩ := ok
      rw [ret] at exactSlice
      exact ⟨pos, small, exactSlice⟩
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    next eq =>
      obtain ⟨rfl, rfl⟩ := ok
      rw [eq.1] at exactSlice
      exact ⟨pos, small, exactSlice⟩

theorem fallthrough (i : Scalar) (n : Nat) (a : Cpu) (live : a.stopped = false) :
    let t := X86.step ⟨i.op, n⟩ a
    t.mem = a.mem ∧ t.rip = a.rip + BitVec.ofNat 64 n ∧ t.stopped = false := by
  obtain ⟨mem, rip, alive, _⟩ := LinkedFlow.scalar_frame i.dst i.body n a live i.legal i.valid
  exact ⟨mem, rip, alive⟩

private theorem ret_mem (a : Cpu) (n : Nat) (live : a.stopped = false) :
    (X86.step ⟨.ret, n⟩ a).mem = a.mem := by
  simp [X86.step, live, Cpu.setReg, Cpu.halt]
  split <;> first | rfl | split <;> rfl

def platform : Platform :=
  ⟨.x86_64, .sequential, Cpu, Bool, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

abbrev State := MachineState platform

def cpu (s : State) : Cpu := (s.cpus 0).arch
def done (s : State) : Bool := (s.cpus 0).control

def retire (s : State) (a : Cpu) (last : Bool) : State :=
  { s with cpus := fun i => if i = 0 then { s.cpus 0 with arch := a, control := last }
                           else s.cpus i }

def issue (s : State) : Option State := do
  guard (!done s && !(cpu s).stopped)
  let (op, n) ← decode (fetch s.memory (cpu s).rip.toNat 15)
  let i := op.elim Op.ret Scalar.op
  return retire s (X86.step ⟨i, n⟩ (cpu s)) op.isNone

def machine : MachineSemantics platform := ⟨fun s l t => l = .tau ∧ issue s = some t⟩

/-- The final 14 bytes are lookahead only. The rank includes the RET. -/
def checkPath : Nat → List UInt8 → Bool
  | 0, _ => false
  | rank + 1, bs =>
    match decode (bs.take 15) with
    | none => false
    | some (none, n) => rank == 0 && bs.length == n + 14
    | some (some _, n) => decide (0 < n ∧ n < bs.length) && checkPath rank (bs.drop n)

def check (pc : Nat) (bs : List UInt8) (rank : Nat) : Bool :=
  decide (pc + bs.length ≤ 2^64) && checkPath rank bs

private theorem take_fetch (m : PhysicalMemory) (a k n : Nat) (h : k ≤ n) :
    (fetch m a n).take k = fetch m a k := by
  induction k generalizing a n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => simp [fetch, ih _ n (by omega)]

/-- A leaf step fetches exactly the instruction it executes at the current
RIP. The remaining lookahead is outside that instruction. -/
theorem issue_exact {s t : State} (ok : issue s = some t) :
    ∃ i : Instr, 0 < i.len ∧ i.len ≤ 15 ∧
      Solver.Binary.decode (fetch s.memory (cpu s).rip.toNat i.len) = some (.user i) ∧
      cpu t = X86.step i (cpu s) := by
  simp only [issue, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨_, _, ⟨op, n⟩, dec, rfl⟩ := ok
  obtain ⟨pos, len, same⟩ := decode_exact dec
  rw [take_fetch _ _ _ _ len] at same
  exact ⟨⟨op.elim Op.ret Scalar.op, n⟩, pos, len, same, by simp [cpu, retire]⟩

private theorem drop_fetch (m : PhysicalMemory) (a k n : Nat) :
    (fetch m a n).drop k = fetch m (a+k) (n-k) := by
  induction k generalizing a n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp [fetch]
    | succ n => simp [fetch, ih, Nat.add_assoc, Nat.add_comm 1]

/-- A witness includes progress. A stuck decoder cannot certify a region. -/
inductive Path : State → Nat → Prop
  | exit {s} : done s = true → Path s 0
  | next {s t k} : issue s = some t → (cpu t).mem = (cpu s).mem →
      Path t k → Path s (k+1)

private theorem enough {bs : List UInt8} {i : Option Scalar × Nat}
    (h : decode (bs.take 15) = some i) : 15 ≤ bs.length := by
  by_cases short : 15 ≤ bs.length
  · exact short
  have ne : min 15 bs.length ≠ 15 := by omega
  simp [decode, guard, ne, failure] at h

theorem path {pc rank : Nat} {bs : List UInt8} {s : State}
    (ok : check pc bs rank = true) (start : done s = false)
    (live : (cpu s).stopped = false) (atPC : (cpu s).rip.toNat = pc)
    (bytes : fetch s.memory pc bs.length = bs) : Path s rank := by
  induction rank generalizing pc bs s with
  | zero => simp [check, checkPath] at ok
  | succ k ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, checkPath] at ok
    obtain ⟨limit, ok⟩ := ok
    cases h : decode (bs.take 15) with
    | none => simp [h] at ok
    | some pair =>
      obtain ⟨op, n⟩ := pair
      have port : fetch s.memory pc 15 = bs.take 15 := by
        rw [← take_fetch _ _ _ _ (enough h), bytes]
      have issued : issue s = some (retire s
          (X86.step ⟨op.elim Op.ret Scalar.op, n⟩ (cpu s)) op.isNone) := by
        simp [issue, guard, start, live, atPC, port, h]
      cases op with
      | none =>
        simp only [h, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨rfl, _⟩ := ok
        refine .next issued ?_ (.exit ?_)
        · simpa [cpu, retire] using ret_mem (cpu s) n live
        · simp [done, retire]
      | some i =>
        simp only [h, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨_, fit⟩, tail⟩ := ok
        let t := retire s (X86.step ⟨i.op, n⟩ (cpu s)) false
        have after : cpu t = X86.step ⟨i.op, n⟩ (cpu s) := by simp [t, cpu, retire]
        obtain ⟨same, rip, alive⟩ := fallthrough i n (cpu s) live
        refine Path.next (t := t) issued (after ▸ same) ?_
        apply ih (pc := pc+n) (bs := bs.drop n)
        · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.length_drop]
          exact ⟨by omega, tail⟩
        · simp [done, t, retire]
        · rwa [after]
        · have small : n < 2^64 := by omega
          rw [after, rip, BitVec.toNat_add, atPC, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]
        · rw [List.length_drop, ← drop_fetch, show t.memory = s.memory from rfl, bytes]

def preserved (s t : State) : Prop :=
  (cpu t).mem = (cpu s).mem ∧ t.memory = s.memory

private theorem code_frame {s t : State} (h : issue s = some t) : t.memory = s.memory := by
  simp only [issue, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, ⟨_, _⟩, _, h⟩ := h
  cases h
  rfl

private theorem Path.step {s t : State} {l : Label} {n : Nat}
    (h : Path s n) (edge : machine.step s l t) :
    preserved s t ∧ ∃ k, n = k+1 ∧ Path t k := by
  obtain ⟨_, run⟩ := edge
  cases h with
  | exit last => simp [issue, guard, last, failure] at run
  | next move same tail =>
    cases Option.some.inj (move.symm.trans run)
    exact ⟨⟨same, code_frame move⟩, _, rfl, tail⟩

/-- The effect graph of a straight-line region retains both memories.
A node is indexed by the number of instructions left to retire. -/
def graphPlatform : Platform := { platform with ArchState := Mem, ControlState := Nat }
abbrev Node := MachineState graphPlatform

def project (s : State) (n : Nat) : Node :=
  { cpus := fun _ => ⟨(cpu s).mem, n, (), ()⟩
    memory := s.memory, memorySys := (), devices := fun _ => (), irq := (), iommu := (), bus := () }

def credit (s : Node) : Nat := (s.cpus 0).control

def graph : MachineSemantics graphPlatform where
  step s l t := l = .tau ∧ credit s = credit t + 1 ∧
    (t.cpus 0).arch = (s.cpus 0).arch ∧ t.memory = s.memory

def simulation : ForwardSim machine graph some where
  rel s node := Path s (credit node) ∧ node = project s (credit node)
  sim := by
    rintro s l t node ⟨p, eq⟩ edge
    obtain ⟨mem, k, dec, next⟩ := p.step edge
    refine ⟨project t k, Steps.single (l := l) ?_, next, rfl⟩
    refine ⟨edge.1, dec, ?_, ?_⟩
    · rw [eq]; exact mem.1
    · rw [eq]; exact mem.2

theorem graph_trace {s t : Node} {tr : Trace} (run : Steps graph s tr t) :
    credit s = tr.length + credit t ∧
    (t.cpus 0).arch = (s.cpus 0).arch ∧ t.memory = s.memory := by
  induction run with
  | refl => simp
  | step edge _ ih =>
    obtain ⟨_, dec, mem, code⟩ := edge
    exact ⟨by rw [List.length_cons, dec, ih.1]; omega,
      ih.2.1.trans mem, ih.2.2.trans code⟩

private theorem Path.trace {s t : State} {tr : Trace} {n : Nat}
    (h : Path s n) (run : Steps machine s tr t) :
    preserved s t ∧ ∃ k, n = tr.length + k ∧ Path t k := by
  obtain ⟨node, steps, tail, eq⟩ :=
    simulation.sound_steps run (s₂ := project s n) ⟨h, rfl⟩
  have same : mapTrace some tr = tr := by
    clear steps run
    induction tr with
    | nil => rfl
    | cons _ _ ih => simp only [mapTrace, ih]
  rw [same] at steps
  obtain ⟨dec, mem, code⟩ := graph_trace steps
  refine ⟨⟨?_, ?_⟩, credit node, dec, tail⟩
  · rw [eq] at mem; exact mem
  · rw [eq] at code; exact code

def contract (init : State) (rank : Nat) : Contract platform where
  pre s := done s = false ∧ (cpu s).stopped = false
  post s := preserved init s ∧ (done s = true ∨ ∃ t, issue s = some t)
  rely _ _ := True
  guarantee := preserved
  traceSafe tr := tr.length ≤ rank

def Verified (pc : Nat) (bs : List UInt8) (rank : Nat) : Prop :=
  ∀ s, done s = false → (cpu s).stopped = false → (cpu s).rip.toNat = pc →
    fetch s.memory pc bs.length = bs → ContractSatisfied machine s (contract s rank)

theorem verified {pc rank : Nat} {bs : List UInt8} (ok : check pc bs rank = true) :
    Verified pc bs rank := by
  intro s start live rip bytes
  have p := path ok start live rip bytes
  refine ⟨⟨start, live⟩, ?_, ?_, ?_⟩
  · rintro _ _ _ ⟨_, run⟩ edge
    obtain ⟨_, _, _, q⟩ := p.trace run
    exact (q.step edge).1
  · rintro _ ⟨_, run⟩
    obtain ⟨mem, _, _, q⟩ := p.trace run
    refine ⟨mem, ?_⟩
    cases q with
    | exit last => exact .inl last
    | next move _ _ => exact .inr ⟨_, move⟩
  · intro tr t run
    obtain ⟨_, _, len, _⟩ := p.trace run
    change tr.length ≤ rank
    omega

open Solver.Machine.Relocation

/-- File-backed executable bytes, interpreted at the runtime PC. -/
def text (img : Image) (a : Nat) : Bool :=
  Solver.Isa.Jit.Elf.backed img (BitVec.ofNat 64 a) 1

theorem fetch_loaded {pc : Nat} {bs : List UInt8} {img : Image} {fixes : List Fix}
    (layout : admissible img fixes = true) (clear : avoids (text img) fixes = true)
    (span : window img (text img) pc bs.length = some bs) (mem : PhysicalMemory) :
    fetch (load (patch img fixes) mem) pc bs.length = bs := by
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp layout).1).1
  have sealed := (load_loaded (patch_check ok fixes) mem).sealed (text img)
  have before : Sealed img (text img) (load (patch img fixes) mem) := by
    intro a b h
    exact sealed a b ((sealedByte_untouched layout (avoids_sound clear) a).trans h)
  exact before.fetch_eq span

theorem Verified.loaded {pc rank : Nat} {bs : List UInt8}
    (proof : Verified pc bs rank) {img : Image} {fixes : List Fix}
    (layout : admissible img fixes = true) (clear : avoids (text img) fixes = true)
    (span : window img (text img) pc bs.length = some bs)
    (s : State) (start : done s = false) (live : (cpu s).stopped = false)
    (rip : (cpu s).rip.toNat = pc) :
    let t := { s with memory := load (patch img fixes) s.memory }
    ContractSatisfied machine t (contract t rank) := by
  apply proof { s with memory := load (Solver.Machine.Relocation.patch img fixes) s.memory } start live rip
  exact fetch_loaded layout clear span s.memory

/-- Project the verified code window over arbitrary other memory. -/
def region (pc : Nat) (bs : List UInt8) : Image :=
  ⟨pc, [⟨pc, ⟨bs.toArray⟩, bs.length, false, true⟩]⟩

def Closed (pc : Nat) (bs : List UInt8) (rank : Nat) : Prop :=
  Verified pc bs rank ∧ ∀ s : State, done s = false → (cpu s).stopped = false →
    (cpu s).rip.toNat = pc →
    let t := { s with memory := load (region pc bs) s.memory }
    ContractSatisfied machine t (contract t rank)

def replay (pc : Nat) (bs : List UInt8) (rank : Nat) : Bool :=
  check pc bs rank && admissible (region pc bs) [] &&
  window (region pc bs) (text (region pc bs)) pc bs.length == some bs

theorem closed {pc rank : Nat} {bs : List UInt8} (ok : replay pc bs rank = true) :
    Closed pc bs rank := by
  simp only [replay, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨proof, layout⟩, span⟩ := ok
  refine ⟨verified proof, ?_⟩
  intro s start live rip
  have h := (verified proof).loaded layout (by rfl) span s start live rip
  exact h

end Solver.Certificate.LinkedLeaf
