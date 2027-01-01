import Solver.EndToEnd.LinkedBlock

/-! Sequential write exclusion over linked x86-64 control flow. By default both
arms must land at checked boundaries. A range can also end on a taken
external branch or a stopped CPU. Back edges need no unrolling. -/
namespace Solver.EndToEnd.LinkedGraph
open Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock
open Solver.Isa.Jit.Expansion.X64 (fetch)

abbrev Table := List (Val × Bytes)

def layout (pc : Val) : Block → Table
  | [] => []
  | b :: bs => (pc, b) :: layout (pc + BitVec.ofNat 64 b.length) bs

def boundary (g : Table) (pc : Val) : Bool :=
  g.any fun node => node.1 == pc

theorem boundary_iff {g : Table} {pc : Val} :
    boundary g pc = true ↔ ∃ b, (pc, b) ∈ g := by
  simp only [boundary, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨_, b⟩, mem, rfl⟩
    exact ⟨b, mem⟩
  · rintro ⟨b, mem⟩
    exact ⟨(pc, b), mem, rfl⟩

inductive Node where
  | scalar (a : Action)
  /-- A signed bit index can take the byte address outside canonical space.
  Keep this in the graph even without Jcc: exact-length blocks cannot stop early. -/
  | bitTest (z : Size) (ea : Ea) (r : GPR)
  | branch (cc : Cc) (disp : Val)

def Node.op : Node → Op
  | .scalar a => a.op
  | .bitTest z ea r => .bit .bt z (.mem ea) (.reg r)
  | .branch cc d => .jcc cc d

def decodeNode := decodeWith (fun
  | .bit .bt z (.mem ea) (.reg r false) => some (.bitTest z ea r)
  | .jcc cc d => some (.branch cc d)
  | op => (LinkedBlock.classify op).map Node.scalar) Node.op

/-- Quantify over exactly the continuations inside this invocation. -/
def Node.successors (P : Val → Bool) (next : Val) : Node → Bool
  | .scalar a => a.terminal || P next
  | .bitTest .. => P next
  | .branch _ d => P next && P (next + d)

/-- Compare the fall-through address with the actual successor. -/
abbrev Cut := Val → Val → Bool

def Node.checkAt (g : Table) (next : Val) (a : Node) (cut : Cut := fun _ _ => false) : Bool :=
  a.successors (fun dst => if cut next dst then true else boundary g dst) next && match a with
  | .scalar x => !x.op.lockIllegal
  | .branch _ d => canonical (next + d)
  | x => !x.op.lockIllegal

def allNodes (g : Table) (P : Val → Val → Node → Bool) : Bool :=
  g.all fun (pc, b) => match decodeNode b with
    | none => false
    | some a => P pc (pc + BitVec.ofNat 64 b.length) a

def checkTable (g : Table) (cut : Cut := fun _ _ => false) : Bool :=
  allNodes g fun _ next a => a.checkAt g next cut

def Node.run (n : Nat) (c : Cpu) : Node → Cpu
  | .scalar a => a.run n c
  | .bitTest z ea r => X86.step ⟨.bit .bt z (.mem ea) (.reg r), n⟩ c
  | .branch cc d => X86.step ⟨.jcc cc d, n⟩ c

def Node.done : Node → Bool
  | .scalar a => a.terminal
  | _ => false

/-- The shared ISA checks the addressed byte, including the signed offset.
On a noncanonical address it stops at the faulting instruction. -/
theorem Node.bitTest_frame (z : Size) (ea : Ea) (r : GPR) (n : Nat) (c : Cpu)
    (live : c.stopped = false) (legal : (bitTest z ea r).op.lockIllegal = false) :
    let next := c.rip + BitVec.ofNat 64 n
    let valid := canonical (bitStringByte c z ea r false next)
    let t := (bitTest z ea r).run n c
    t.mem = c.mem ∧ t.stopped = !valid ∧ t.rip = if valid then next else c.rip := by
  simp only [op] at legal
  simp only [run, X86.step, live, legal, Bool.false_eq_true, ite_false]
  cases h : canonical (bitStringByte c z ea r false (c.rip + BitVec.ofNat 64 n))
  · cases hm : c.ms <;> simp [Cpu.halt, Cpu.stopped, hm]
  · exact ⟨rfl, live, rfl⟩

variable {cut : Cut}

theorem Node.retire {g : Table} {a : Node} {n : Nat} {c : Cpu} (live : c.stopped = false)
    (ok : a.checkAt g (c.rip + BitVec.ofNat 64 n) cut = true) (P : Val → Bool)
    (all : a.successors P (c.rip + BitVec.ofNat 64 n) = true) :
    (a.run n c).mem = c.mem ∧ (a.done = false →
      (a.run n c).stopped = false → P (a.run n c).rip = true) := by
  have legal := (Bool.and_eq_true_iff.mp ok).2
  cases a with
  | scalar a =>
    obtain ⟨same, next⟩ := a.frame n c live (by simpa only [op, Bool.not_eq_true'] using legal)
    refine ⟨same, fun more _ => ?_⟩
    change a.terminal = false at more
    obtain ⟨rip, _⟩ := next more
    simpa [successors, run, rip, more] using all
  | bitTest z ea r =>
    obtain ⟨mem, stop, pc⟩ := Node.bitTest_frame z ea r n c live
      (by simpa only [Bool.not_eq_true'] using legal)
    refine ⟨mem, fun _ running => ?_⟩
    rw [stop, Bool.not_eq_false'] at running
    rw [pc, ite_eq_left running]
    exact all
  | branch cc d =>
    obtain ⟨fall, taken⟩ := Bool.and_eq_true_iff.mp all
    have canon : canonical (c.rip + BitVec.ofNat 64 n + d) = true := legal
    have lock : (Op.jcc cc d).lockIllegal = false := rfl
    simp only [run, X86.step, live, lock, Bool.false_eq_true, ite_false]
    split
    · simp only [Cpu.setRipChecked, canon, ite_true]
      exact ⟨trivial, fun _ _ => taken⟩
    · exact ⟨rfl, fun _ _ => fall⟩

theorem Node.frame {g : Table} {a : Node} {n : Nat} {c : Cpu} (live : c.stopped = false)
    (ok : a.checkAt g (c.rip + BitVec.ofNat 64 n) = true) :
    (a.run n c).mem = c.mem ∧ (a.done = false →
      (a.run n c).stopped = false → boundary g (a.run n c).rip = true) := by
  exact Node.retire live ok (boundary g) (Bool.and_eq_true_iff.mp ok).1

variable {p : Platform} {i : CpuId} {g : Table}

def Good (g : Table) (s : State p) (i : CpuId) (cut : Cut := fun _ _ => false) : Prop :=
  let c := cpu s i
  s.memory = mirror c.mem ∧ checkTable g cut = true ∧
  (∀ pc b, (pc, b) ∈ g → fetch c.mem pc b.length = b) ∧
  (code s i ≠ [] → c.stopped = false ∧ boundary g c.rip = true)

/-- Concrete execution gets only the span width at RIP. Decode failure
permits arbitrary changes. The graph uses the fixed bytes at that node.
The static policy sees the decoded node. The cut also sees the retired RIP. -/
def machine (p : Platform) (i : CpuId) (g : Table) (concrete : Bool)
    (finish : Val → Node → Bool := fun _ => Node.done) (cut : Cut := fun _ _ => false) :
    MachineSemantics (platform p) where
  step s l t := l = .tau ∧ code s i ≠ [] ∧
    ∃ b, ((cpu s i).rip, b) ∈ g ∧
      match decodeNode (if concrete then fetch (cpu s i).mem (cpu s i).rip b.length else b) with
      | none => True
      | some a => t = install s i (a.run b.length (cpu s i))
        (if finish ((cpu s i).rip + BitVec.ofNat 64 b.length) a ||
            (a.run b.length (cpu s i)).stopped then []
         else if cut ((cpu s i).rip + BitVec.ofNat 64 b.length) (a.run b.length (cpu s i)).rip
           then [] else code s i)

/-- The concrete step selects a checked node at the current RIP. The
same witness drives the lifted step, memory frame, and progress bound. -/
theorem checked_step {finish : Val → Node → Bool} {s t : State p} {l : Label} (ok : Good g s i cut)
    (step : (machine p i g true finish cut).step s l t) :
    (machine p i g false finish cut).step s l t ∧ code s i ≠ [] ∧
    ∃ b a, ((cpu s i).rip, b) ∈ g ∧ decodeNode b = some a ∧
      a.checkAt g ((cpu s i).rip + BitVec.ofNat 64 b.length) cut = true ∧
      t = install s i (a.run b.length (cpu s i))
        (if finish ((cpu s i).rip + BitVec.ofNat 64 b.length) a ||
            (a.run b.length (cpu s i)).stopped then []
         else if cut ((cpu s i).rip + BitVec.ofNat 64 b.length) (a.run b.length (cpu s i)).rip
           then [] else code s i) := by
  obtain ⟨rfl, more, b, mem, run⟩ := step
  simp only [ite_true, ok.2.2.1 _ _ mem] at run
  refine ⟨⟨rfl, more, b, mem, run⟩, more, ?_⟩
  have here := List.all_eq_true.mp ok.2.1 _ mem
  cases h : decodeNode b with
  | none => simp [h] at here
  | some a =>
    simp only [h] at run here
    exact ⟨b, a, mem, h, here, run⟩

theorem advance {s t : State p} {l : Label} (ok : Good g s i cut)
    (step : (machine p i g true (cut := cut)).step s l t) :
    Good g t i cut ∧ (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory ∧
      (machine p i g false (cut := cut)).step s l t := by
  obtain ⟨lifted, more, b, a, _, _, here, rfl⟩ := checked_step ok step
  obtain ⟨mirrorEq, ck, bytes, ready⟩ := ok
  obtain ⟨same, next⟩ := Node.retire (ready more).1 here _ (Bool.and_eq_true_iff.mp here).1
  refine ⟨?_, by rw [cpu_install, same], ?_, lifted⟩
  · simp only [Good, cpu_install, code_install]
    refine ⟨rfl, ck, by rw [same]; exact bytes, fun ne => ?_⟩
    cases hd : a.done
    · have hfin : (finish ((cpu s i).rip + BitVec.ofNat 64 b.length) a ||
          (a.run b.length (cpu s i)).stopped) = false := by
        by_contra h
        rw [Bool.not_eq_false'] at h
        simp [h] at ne
      have running : (a.run b.length (cpu s i)).stopped = false :=
        (Bool.or_eq_false_iff.mp hfin).2
      have notcut : cut ((cpu s i).rip + BitVec.ofNat 64 b.length)
          (a.run b.length (cpu s i)).rip = false := by
        by_contra h
        rw [Bool.not_eq_false'] at h
        simp [hfin, h] at ne
      exact ⟨running, by simpa [notcut] using next hd running⟩
    · simp [hd] at ne
  · change mirror (a.run b.length (cpu s i)).mem = s.memory
    rw [same, mirrorEq]

/-- A fault closes the invocation even if the faulting RIP is still a boundary. -/
theorem stopped_no_step {s : State p} (ok : Good g s i cut) (halt : (cpu s i).stopped = true)
    (concrete : Bool) (finish : Val → Node → Bool) (cut : Cut := fun _ _ => false)
    (l : Label) (t : State p) :
    ¬ (machine p i g concrete finish cut).step s l t := by
  intro step
  exact Bool.noConfusion (halt.symm.trans (ok.2.2.2 step.2.1).1)

theorem progressWith (finish : Val → Node → Bool) {s : State p} (ok : Good g s i cut)
    (more : code s i ≠ []) :
    ∃ t, (machine p i g true finish cut).step s .tau t := by
  obtain ⟨b, mem⟩ := boundary_iff.mp (ok.2.2.2 more).2
  have checked := List.all_eq_true.mp ok.2.1 _ mem
  cases dec : decodeNode b with
  | none => simp [dec] at checked
  | some a =>
    refine ⟨install s i (a.run b.length (cpu s i))
        (if finish ((cpu s i).rip + BitVec.ofNat 64 b.length) a ||
            (a.run b.length (cpu s i)).stopped then []
         else if cut ((cpu s i).rip + BitVec.ofNat 64 b.length) (a.run b.length (cpu s i)).rip
           then [] else code s i),
      rfl, more, b, mem, ?_⟩
    simp only [ite_true, ok.2.2.1 _ _ mem, dec]

theorem progress {s : State p} (ok : Good g s i cut) (more : code s i ≠ []) :
    ∃ t, (machine p i g true (cut := cut)).step s .tau t :=
  progressWith (fun _ => Node.done) ok more

def simulation (p : Platform) (i : CpuId) (g : Table) (cut : Cut := fun _ _ => false) :
    ForwardSim (machine p i g true (cut := cut)) (machine p i g false (cut := cut)) some where
  rel s t := Good g s i cut ∧ s = t
  sim := by
    rintro s l t _ ⟨ok, rfl⟩ step
    obtain ⟨good, _, _, lifted⟩ := advance ok step
    exact ⟨_, Steps.single lifted, good, rfl⟩

def contract (p : Platform) (i : CpuId) (g : Table) (cut : Cut := fun _ _ => false) : Contract (platform p) where
  pre s := Good g s i cut
  post s := Good g s i cut ∧ (code s i ≠ [] → ∃ t, (machine p i g true (cut := cut)).step s .tau t)
  rely _ _ := True
  guarantee s t := (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory
  traceSafe _ := True

theorem verified {s : State p} (ok : Good g s i cut) :
    ContractSatisfied (machine p i g true (cut := cut)) s (contract p i g cut) := by
  refine Solver.Binary.checked_execution ok (fun _ h => ⟨h, progress h⟩) (fun _ => trivial) ?_
  intro u l t good step
  obtain ⟨next, mem, ram, _⟩ := advance good step
  exact ⟨next, mem, ram⟩

theorem windows {c : Cpu} {pc : Val} {xs : Block}
    (hit : fetch c.mem pc xs.flatten.length = xs.flatten) :
    ∀ addr b, (addr, b) ∈ layout pc xs → fetch c.mem addr b.length = b := by
  induction xs generalizing pc with
  | nil => simp [layout]
  | cons x xs ih =>
    rw [List.flatten_cons] at hit
    obtain ⟨front, back⟩ := split_fetch hit
    intro addr b h
    rcases List.mem_cons.mp h with eq | tail
    · cases eq; exact front
    · exact ih back _ _ tail

def accept (pc : Nat) (xs : Block) (cut : Cut := fun _ _ => false) : Bool :=
  (!xs.isEmpty && decide (pc + xs.flatten.length ≤ 2^64)) &&
    checkTable (layout (BitVec.ofNat 64 pc) xs) cut

/-- Fall-through always needs a boundary, including at the last byte.
Only a distinct taken target outside the entire extent ends the invocation. -/
def outside (pc size : Nat) : Cut := fun next dst =>
  dst != next && decide (dst.toNat < pc ∨ pc + size ≤ dst.toNat)

def acceptExit (pc : Nat) (xs : Block) : Bool :=
  accept pc xs (outside pc xs.flatten.length) && !accept pc xs

theorem good_install {pc : Nat} {xs : Block} (s : State p) (i : CpuId) (m : Mem)
    (ok : accept pc xs cut = true) (hit : fetch m (BitVec.ofNat 64 pc) xs.flatten.length = xs.flatten) :
    Good (layout (BitVec.ofNat 64 pc) xs)
      (install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 pc, ms := none } xs) i cut := by
  simp only [Good, cpu_install, code_install]
  refine ⟨rfl, (Bool.and_eq_true_iff.mp ok).2, windows (c := { cpu s i with mem := m }) hit, ?_⟩
  intro ne
  cases xs with
  | nil => contradiction
  | cons b bs => exact ⟨rfl, boundary_iff.mpr ⟨b, List.mem_cons_self ..⟩⟩

open Solver.Machine.Image in
def Receipt (pc : Nat) (raw : List UInt8) (xs : Block) : Prop :=
  xs ≠ [] ∧ xs.flatten = raw.map UInt8.toBitVec ∧
  ∀ (p : Platform) (s : State p) (i : CpuId),
    let start := entry s i pc xs
    let g := layout (BitVec.ofNat 64 pc) xs
    ContractSatisfied (machine p i g true) start (contract p i g) ∧
    (∀ tr t, Steps (machine p i g true) start tr t →
      Steps (machine p i g false) start (mapTrace some tr) t) ∧
    ∀ file img, parse file false = some img →
      window img (fun _ => true) pc raw.length = some raw →
      ∀ before, X64.fetch (cpu start i) raw.length =
        (Solver.Machine.Image.fetch (load img before) pc raw.length).map UInt8.toBitVec

open Solver.Machine.Image in
theorem replay {pc : Nat} {raw : List UInt8} {xs : Block}
    (ok : accept pc xs = true) (bytes : xs.flatten = raw.map UInt8.toBitVec) :
    Receipt pc raw xs := by
  have ne : xs ≠ [] := by intro h; simp [accept, h] at ok
  have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  refine ⟨ne, bytes, ?_⟩
  intro p s i start g
  have good : Good g start i :=
    good_install s i _ ok (fetched (cpu s i).mem pc xs.flatten bound)
  refine ⟨verified good, ?_, fun _ _ parsed w => entry_loaded bound bytes s i parsed w⟩
  intro tr t path
  obtain ⟨_, graph, _, rfl⟩ := (simulation p i g).sound_steps path
    (s₂ := start) ⟨good, rfl⟩
  exact graph

end Solver.EndToEnd.LinkedGraph
