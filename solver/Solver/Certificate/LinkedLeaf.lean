import Solver.Isa.Jit.X86
import Solver.Isa.Jit.Elf
import Solver.Machine.Relocation
import Solver.ThirdParty.EDSL.ELF.Format

/-! Forward-branching x86-64 regions on a sequential instruction port. The
decoder consumes the actual fetch at RIP. There is no candidate table in
the transition relation. A RET ends the invocation, including a faulting
return. The data port is the ISA memory, independent of the code mapping. -/
namespace Solver.Certificate.LinkedLeaf
open Solver.Core Solver.Machine.Image X86

/-- Data reads and register updates allowed between direct transfers. -/
def linear : Op → Bool
  | .nop _ | .endbr64 | .lea .. | .mov _ (.reg ..) _ | .movx ..
  | .setcc _ (.reg ..) | .cmov .. | .un _ _ (.reg ..) | .shift _ _ (.reg ..) _
  | .rot _ _ (.reg ..) _ | .bin _ _ (.reg ..) _ => true
  | .bin .cmp _ a b | .bin .test _ a b => wellFormed2 a b
  | .imulr z .. => imulrEncodable z
  | _ => false

structure Scalar where
  op : Op
  supported : linear op = true
  legal : op.lockIllegal = false

set_option maxHeartbeats 2000000 in
theorem fallthrough (i : Scalar) (n : Nat) (a : Cpu) (live : a.stopped = false) :
    let t := X86.step ⟨i.op, n⟩ a
    t.mem = a.mem ∧ t.rip = a.rip + BitVec.ofNat 64 n ∧ t.stopped = false := by
  obtain ⟨op, supported, legal⟩ := i
  dsimp only
  unfold linear at supported
  split at supported <;> try contradiction
  all_goals
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false]
    first
    | exact ⟨rfl, rfl, live⟩
    | simp only [supported, Bool.not_true, Bool.false_eq_true, ite_false]
      exact ⟨rfl, rfl, live⟩
    | simp only [wellFormed2, Operand.isMem, Bool.false_and, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false]
      split <;> exact ⟨rfl, rfl, live⟩
    | split <;> exact ⟨rfl, rfl, live⟩
    | split <;> split <;> exact ⟨rfl, rfl, live⟩

inductive Action where
  | linear (i : Scalar)
  | branch (c : Cc) (d : Val)
  | jump (d : Val)

def Action.op : Action → Op
  | .linear i => i.op
  | .branch c d => .jcc c d
  | .jump d => .jmp (.rel d)

def Action.target (next : Val) : Action → Option Val
  | .branch _ d | .jump d => some (next + d)
  | _ => none

def Action.safe (next : Val) (tail : List Val) : Action → Bool
  | .branch _ d => canonical (next + d) && tail.contains (next + d) && tail.contains next
  | .jump d => canonical (next + d) && tail.contains (next + d)
  | _ => tail.contains next

theorem Action.frame (a : Action) (s : Cpu) (n : Nat) (live : s.stopped = false)
    {tail : List Val} (safe : a.safe (s.rip + BitVec.ofNat 64 n) tail = true) :
    let t := X86.step ⟨a.op, n⟩ s
    t.mem = s.mem ∧ t.stopped = false ∧ t.rip ∈ tail := by
  cases a with
  | linear i =>
    obtain ⟨mem, pc, run⟩ := fallthrough i n s live
    exact ⟨mem, run, pc ▸ (by simpa [Action.safe] using safe)⟩
  | branch c d =>
    simp [Action.safe] at safe
    simp only [op, X86.step, live, Op.lockIllegal, Bool.false_eq_true, ite_false]
    by_cases taken : c.eval s.flags = true
    · simp only [taken, ite_true, Cpu.setRipChecked, safe.1.1]
      exact ⟨rfl, live, safe.1.2⟩
    · simp only [taken]
      exact ⟨rfl, live, safe.2⟩
  | jump d =>
    simp [Action.safe] at safe
    simp only [op, X86.step, live, Op.lockIllegal, Bool.false_eq_true, ite_false]
    simp only [Cpu.setRipChecked, safe.1, ite_true]
    exact ⟨rfl, live, safe.2⟩

def instruction (bs : List UInt8) : Option (Option Action × Nat) := do
  guard (bs.length == 15)
  let (.user i, n) ← Solver.Isa.Jit.X64.decodeWindow bs | none
  match i.op with
  | .ret => return (none, n)
  | .jcc c d => return (some (.branch c d), n)
  | .jmp (.rel d) => return (some (.jump d), n)
  | op =>
    if h : linear op = true ∧ op.lockIllegal = false then
      return (some (.linear ⟨op, h.1, h.2⟩), n)
    none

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
  let (op, n) ← instruction (fetch s.memory (cpu s).rip.toNat 15)
  let i := op.elim Op.ret Action.op
  return retire s (X86.step ⟨i, n⟩ (cpu s)) op.isNone

def machine : MachineSemantics platform := ⟨fun s l t => l = .tau ∧ issue s = some t⟩

/-- Check each instruction once, from the end of the layout back to its
entry. Every successor must already be a certified instruction boundary.
The final 14 bytes are only lookahead for the last RET. -/
def plan : Nat → Nat → List UInt8 → Option (List Val)
  | 0, _, bs => if bs.length == 14 then some [] else none
  | rank + 1, pc, bs => do
    let (op, n) ← instruction (bs.take 15)
    guard (0 < n && n < bs.length)
    let tail ← plan rank (pc+n) (bs.drop n)
    guard (op.all fun a => a.safe (BitVec.ofNat 64 pc + BitVec.ofNat 64 n) tail)
    return BitVec.ofNat 64 pc :: tail

def check (pc : Nat) (bs : List UInt8) (rank : Nat) : Bool :=
  decide (pc + bs.length ≤ 2^64) && rank != 0 && (plan rank pc bs).isSome

private theorem take_fetch (m : PhysicalMemory) (a k n : Nat) (h : k ≤ n) :
    (fetch m a n).take k = fetch m a k := by
  induction k generalizing a n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => simp [fetch, ih _ n (by omega)]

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

private theorem enough {bs : List UInt8} {i : Option Action × Nat}
    (h : instruction (bs.take 15) = some i) : 15 ≤ bs.length := by
  by_cases short : 15 ≤ bs.length
  · exact short
  have ne : min 15 bs.length ≠ 15 := by omega
  simp [instruction, guard, ne, failure] at h

/-- The trace length can depend on flags. All paths fit the same budget,
including paths which skip instructions or return before the final RET. -/
private theorem planned {pc rank : Nat} {bs : List UInt8} {pcs : List Val}
    (ok : plan rank pc bs = some pcs) (limit : pc + bs.length ≤ 2^64)
    {s : State} (start : done s = false) (live : (cpu s).stopped = false)
    (atPC : (cpu s).rip ∈ pcs) (bytes : fetch s.memory pc bs.length = bs) :
    ∃ k, k ≤ rank ∧ Path s k := by
  induction rank generalizing pc bs pcs s with
  | zero => simp [plan] at ok; obtain ⟨_, rfl⟩ := ok; contradiction
  | succ k ih =>
    simp only [plan, Option.bind_eq_bind, Option.bind_eq_some_iff, guard,
      pure, failure, Option.some.injEq] at ok
    obtain ⟨⟨op, n⟩, dec, _, fit, tail, rest, _, safe, rfl⟩ := ok
    have size : n < bs.length := by
      split at fit
      · rename_i h
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      · contradiction
    have suffix : ∀ (t : State), t.memory = s.memory → done t = false →
        (cpu t).stopped = false → (cpu t).rip ∈ tail → ∃ m, m ≤ k ∧ Path t m := by
      intro t mem run active member
      apply ih rest (by rw [List.length_drop]; omega) run active member
      rw [List.length_drop, ← drop_fetch, mem, bytes]
    rcases List.mem_cons.mp atPC with here | later
    · have port : fetch s.memory (cpu s).rip.toNat 15 = bs.take 15 := by
        rw [here, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          ← take_fetch _ _ _ _ (enough dec), bytes]
      have issued : issue s = some (retire s
          (X86.step ⟨op.elim Op.ret Action.op, n⟩ (cpu s)) op.isNone) := by
        simp [issue, guard, start, live, port, dec]
      cases op with
      | none =>
        refine ⟨1, by omega, .next issued ?_ (.exit ?_)⟩
        · simpa [cpu, retire] using ret_mem (cpu s) n live
        · simp [done, retire]
      | some a =>
        let t := retire s (X86.step ⟨a.op, n⟩ (cpu s)) false
        have after : cpu t = X86.step ⟨a.op, n⟩ (cpu s) := by simp [t, cpu, retire]
        have valid : a.safe ((cpu s).rip + BitVec.ofNat 64 n) tail = true := by
          rw [here]
          simpa [Option.all] using safe
        obtain ⟨same, alive, next⟩ := a.frame (cpu s) n live valid
        obtain ⟨m, le, path⟩ := suffix t rfl (by simp [done, t, retire])
          (by rwa [after]) (by rwa [after])
        exact ⟨m+1, by omega, .next (t := t) issued (by rwa [after]) path⟩
    · obtain ⟨m, le, path⟩ := suffix s rfl start live later
      exact ⟨m, by omega, path⟩

theorem path {pc rank : Nat} {bs : List UInt8} {s : State}
    (ok : check pc bs rank = true) (start : done s = false)
    (live : (cpu s).stopped = false) (atPC : (cpu s).rip.toNat = pc)
    (bytes : fetch s.memory pc bs.length = bs) : ∃ k, k ≤ rank ∧ Path s k := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨limit, pos⟩, pcs, planOk⟩ := ok
  refine planned planOk limit start live ?_ bytes
  cases rank with
  | zero => contradiction
  | succ k =>
    simp only [plan, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at planOk
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := planOk
    simp [← atPC]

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

/-- The effect graph of a concrete path retains both memories.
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
  obtain ⟨_, bound, p⟩ := path ok start live rip bytes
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

theorem Verified.loaded {pc rank : Nat} {bs : List UInt8}
    (proof : Verified pc bs rank) {img : Image} {fixes : List Fix}
    (layout : admissible img fixes = true) (clear : avoids (text img) fixes = true)
    (span : window img (text img) pc bs.length = some bs)
    (s : State) (start : done s = false) (live : (cpu s).stopped = false)
    (rip : (cpu s).rip.toNat = pc) :
    let t := { s with memory := load (patch img fixes) s.memory }
    ContractSatisfied machine t (contract t rank) := by
  apply proof { s with memory := load (Solver.Machine.Relocation.patch img fixes) s.memory } start live rip
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp layout).1).1
  have sealed := (load_loaded (patch_check ok fixes) s.memory).sealed (text img)
  have before : Sealed img (text img) (load (patch img fixes) s.memory) := by
    intro a b h
    exact sealed a b ((sealedByte_untouched layout (avoids_sound clear) a).trans h)
  exact before.fetch_eq span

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
