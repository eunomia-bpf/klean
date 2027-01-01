import Solver.EndToEnd.LinkedBlock

/-! Sequential write exclusion over linked x86-64 control flow. Both arms
of each conditional branch must land at checked instruction boundaries.
Back edges need no unrolling. The invocation ends on RET or direct JMP. -/
namespace Solver.EndToEnd.LinkedGraph
open Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock
open Solver.Isa.Jit.Expansion.X64 (fetch fetch_append)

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
  | branch (cc : Cc) (disp : Val)

def decodeNode (b : Bytes) : Option Node := do
  match b with
  | [op, d] =>
    if op.toNat / 16 == 7 then
      return .branch (← Cc.all[op.toNat % 16]?) (d.signExtend 64)
  | 0x0f :: op :: ds =>
    if op.toNat / 16 == 8 then
      guard (ds.length == 4)
      let .ok d := EDSL.ELF.readNat ds 0 4 | none
      return .branch (← Cc.all[op.toNat % 16]?) ((BitVec.ofNat 32 d).signExtend 64)
  | _ => pure ()
  return .scalar (← decode b)

def Node.checkAt (g : Table) (next : Val) : Node → Bool
  | .scalar a => !a.op.lockIllegal && (a.terminal || boundary g next)
  | .branch _ d => boundary g next && canonical (next + d) && boundary g (next + d)

def checkTable (g : Table) : Bool :=
  g.all fun (pc, b) => match decodeNode b with
    | none => false
    | some a => a.checkAt g (pc + BitVec.ofNat 64 b.length)

def Node.run (n : Nat) (c : Cpu) : Node → Cpu
  | .scalar a => a.run n c
  | .branch cc d => X86.step ⟨.jcc cc d, n⟩ c

def Node.done : Node → Bool
  | .scalar a => a.terminal
  | .branch .. => false

theorem Node.frame {g : Table} {a : Node} {n : Nat} {c : Cpu} (live : c.stopped = false)
    (ok : a.checkAt g (c.rip + BitVec.ofNat 64 n) = true) :
    (a.run n c).mem = c.mem ∧ (a.done = false →
      (a.run n c).stopped = false ∧ boundary g (a.run n c).rip = true) := by
  cases a with
  | scalar a =>
    simp only [checkAt, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨same, next⟩ := a.frame n c live ok.1
    refine ⟨same, fun more => ?_⟩
    change a.terminal = false at more
    obtain ⟨rip, alive⟩ := next more
    exact ⟨alive, by simpa [run, rip, more] using ok.2⟩
  | branch cc d =>
    simp only [checkAt, Bool.and_eq_true] at ok
    have legal : (Op.jcc cc d).lockIllegal = false := rfl
    simp only [run, X86.step, live, legal, Bool.false_eq_true, ite_false]
    split
    · simp only [Cpu.setRipChecked, ok.1.2, ite_true]
      exact ⟨trivial, fun _ => ⟨live, ok.2⟩⟩
    · exact ⟨rfl, fun _ => ⟨live, ok.1.1⟩⟩

variable {p : Platform} {i : CpuId} {g : Table}

def Good (g : Table) (s : State p) (i : CpuId) : Prop :=
  let c := cpu s i
  s.memory = mirror c.mem ∧ checkTable g = true ∧
  (∀ pc b, (pc, b) ∈ g → fetch c.mem pc b.length = b) ∧
  (code s i ≠ [] → c.stopped = false ∧ boundary g c.rip = true)

/-- Concrete execution gets only the span width at RIP. Decode failure
permits arbitrary changes. The graph uses the fixed bytes at that node. -/
def machine (p : Platform) (i : CpuId) (g : Table) (concrete : Bool) :
    MachineSemantics (platform p) where
  step s l t := l = .tau ∧ code s i ≠ [] ∧
    ∃ b, ((cpu s i).rip, b) ∈ g ∧
      match decodeNode (if concrete then fetch (cpu s i).mem (cpu s i).rip b.length else b) with
      | none => True
      | some a => t = install s i (a.run b.length (cpu s i)) (if a.done then [] else code s i)

theorem advance {s t : State p} {l : Label} (ok : Good g s i)
    (step : (machine p i g true).step s l t) :
    Good g t i ∧ (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory ∧
      (machine p i g false).step s l t := by
  obtain ⟨mirrorEq, ck, bytes, ready⟩ := ok
  obtain ⟨rfl, more, b, mem, run⟩ := step
  have hit := bytes _ _ mem
  simp only [ite_true, hit] at run
  have lifted : (machine p i g false).step s .tau t := ⟨rfl, more, b, mem, run⟩
  have here := List.all_eq_true.mp ck _ mem
  cases h : decodeNode b with
  | none => simp [h] at here
  | some a =>
    simp only [h] at run here
    subst t
    obtain ⟨same, next⟩ := Node.frame (ready more).1 here
    refine ⟨?_, by rw [cpu_install, same], ?_, lifted⟩
    · simp only [Good, cpu_install, code_install]
      refine ⟨rfl, ck, by rw [same]; exact bytes, fun ne => next ?_⟩
      cases hd : a.done
      · rfl
      · simp [hd] at ne
    · change mirror (a.run b.length (cpu s i)).mem = s.memory
      rw [same, mirrorEq]

theorem progress {s : State p} (ok : Good g s i) (more : code s i ≠ []) :
    ∃ t, (machine p i g true).step s .tau t := by
  obtain ⟨b, mem⟩ := boundary_iff.mp (ok.2.2.2 more).2
  suffices ∃ t : State p, (match decodeNode (fetch (cpu s i).mem (cpu s i).rip b.length) with
      | none => True
      | some a => t = install s i (a.run b.length (cpu s i))
          (if a.done then [] else code s i)) by
    obtain ⟨t, ht⟩ := this
    exact ⟨t, rfl, more, b, mem, ht⟩
  cases decodeNode (fetch (cpu s i).mem (cpu s i).rip b.length) with
  | none => exact ⟨s, trivial⟩
  | some a => exact ⟨_, rfl⟩

def simulation (p : Platform) (i : CpuId) (g : Table) :
    ForwardSim (machine p i g true) (machine p i g false) some where
  rel s t := Good g s i ∧ s = t
  sim := by
    rintro s l t _ ⟨ok, rfl⟩ step
    obtain ⟨good, _, _, lifted⟩ := advance ok step
    exact ⟨_, Steps.single lifted, good, rfl⟩

def contract (p : Platform) (i : CpuId) (g : Table) : Contract (platform p) where
  pre s := Good g s i
  post s := Good g s i ∧ (code s i ≠ [] → ∃ t, (machine p i g true).step s .tau t)
  rely _ _ := True
  guarantee s t := (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory
  traceSafe _ := True

theorem verified {s : State p} (ok : Good g s i) :
    ContractSatisfied (machine p i g true) s (contract p i g) := by
  have inv : ∀ u, Reachable (machine p i g true) s u → Good g u i :=
    Reachable.invariant_induction (Inv := fun u => Good g u i) ok
      (fun _ _ _ good step => (advance good step).1)
  refine ⟨ok, ?_, fun u h => ⟨inv u h, progress (inv u h)⟩, fun _ _ _ => trivial⟩
  intro u l t reach step
  obtain ⟨_, mem, ram, _⟩ := advance (inv u reach) step
  exact ⟨mem, ram⟩

theorem windows {c : Cpu} {pc : Val} {xs : Block}
    (hit : fetch c.mem pc xs.flatten.length = xs.flatten) :
    ∀ addr b, (addr, b) ∈ layout pc xs → fetch c.mem addr b.length = b := by
  induction xs generalizing pc with
  | nil => simp [layout]
  | cons x xs ih =>
    rw [List.flatten_cons, List.length_append, fetch_append] at hit
    have size : (fetch c.mem pc x.length).length = x.length := by simp [fetch]
    obtain ⟨front, back⟩ := List.append_inj hit size
    intro addr b h
    rcases List.mem_cons.mp h with eq | tail
    · cases eq; exact front
    · exact ih back _ _ tail

def accept (pc : Nat) (xs : Block) : Bool :=
  (!xs.isEmpty && decide (pc + xs.flatten.length ≤ 2^64)) &&
    checkTable (layout (BitVec.ofNat 64 pc) xs)

/-- Enter a graph with the current CPU and store, including flags set by a predecessor. -/
theorem goodAt {s : State p} {pc : Nat} {xs : Block}
    (ok : accept pc xs = true) (ram : s.memory = mirror (cpu s i).mem)
    (live : (cpu s i).stopped = false) (atPC : (cpu s i).rip = BitVec.ofNat 64 pc)
    (hit : X64.fetch (cpu s i) xs.flatten.length = xs.flatten) :
    Good (layout (BitVec.ofNat 64 pc) xs) s i := by
  change fetch (cpu s i).mem (cpu s i).rip xs.flatten.length = xs.flatten at hit
  rw [atPC] at hit
  refine ⟨ram, (Bool.and_eq_true_iff.mp ok).2, windows (c := cpu s i) hit,
    fun _ => ⟨live, ?_⟩⟩
  rw [atPC]
  cases xs with
  | nil => simp [accept] at ok
  | cons x tail => exact boundary_iff.mpr ⟨x, List.mem_cons_self ..⟩

/-- The invariant covers every finite prefix, including repeated visits to a node. -/
theorem Good.steps {s t : State p} {tr : Trace} (ok : Good g s i)
    (path : Steps (machine p i g true) s tr t) :
    Steps (machine p i g false) s (mapTrace some tr) t ∧
    (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory := by
  induction path with
  | refl => exact ⟨.refl _, rfl, rfl⟩
  | step first _ ih =>
    obtain ⟨next, mem, ram, lifted⟩ := advance ok first
    obtain ⟨rest, mem', ram'⟩ := ih next
    exact ⟨.step lifted rest, mem'.trans mem, ram'.trans ram⟩

/-- A nonempty continuation at the actual instruction pointer. A back edge
requires no bound on the number of steps taken before the next transfer. -/
def Runs (s : State p) (i : CpuId) (pc : Nat) (xs : Block) : Prop :=
  let g := layout (BitVec.ofNat 64 pc) xs
  code s i ≠ [] ∧ ContractSatisfied (machine p i g true) s (contract p i g) ∧
  ∀ tr t, Steps (machine p i g true) s tr t →
    Steps (machine p i g false) s (mapTrace some tr) t ∧
    (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory

theorem runs {s : State p} {pc : Nat} {xs : Block}
    (ok : accept pc xs = true) (ram : s.memory = mirror (cpu s i).mem)
    (live : (cpu s i).stopped = false) (atPC : (cpu s i).rip = BitVec.ofNat 64 pc)
    (hit : X64.fetch (cpu s i) xs.flatten.length = xs.flatten)
    (more : code s i ≠ []) : Runs s i pc xs := by
  have good := goodAt ok ram live atPC hit
  exact ⟨more, verified good, fun _ _ => good.steps⟩

/-- The jump has already retired. Only the control annotation changes. -/
def resume (s : State p) (i : CpuId) (xs : Block) : State p :=
  replaceCpu s i { s.cpus i with control := xs }

theorem follow {s : State p} {pc : Nat} {xs : Block}
    (ok : accept pc xs = true) (ram : s.memory = mirror (cpu s i).mem)
    (live : (cpu s i).stopped = false) (atPC : (cpu s i).rip = BitVec.ofNat 64 pc)
    (hit : fetch (cpu s i).mem (BitVec.ofNat 64 pc) xs.flatten.length = xs.flatten) :
    cpu (resume s i xs) i = cpu s i ∧ (resume s i xs).memory = s.memory ∧
    Runs (resume s i xs) i pc xs := by
  have same : cpu (resume s i xs) i = cpu s i := by simp [resume, replaceCpu, cpu]
  refine ⟨same, rfl, runs ok ?_ ?_ ?_ ?_ ?_⟩
  · rw [same]; exact ram
  · rw [same]; exact live
  · rw [same]; exact atPC
  · rw [same]
    change fetch (cpu s i).mem (cpu s i).rip xs.flatten.length = xs.flatten
    rwa [atPC]
  · have ne : xs ≠ [] := by intro h; simp [accept, h] at ok
    simpa [resume, replaceCpu, code] using ne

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
  obtain ⟨⟨_, bound⟩, _⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  refine ⟨ne, bytes, ?_⟩
  intro p s i start g
  have hit : X64.fetch (cpu start i) xs.flatten.length = xs.flatten := by
    simp only [start, entry, cpu_install]
    exact fetched _ _ _ (of_decide_eq_true bound)
  have atPC : (cpu start i).rip = BitVec.ofNat 64 pc := by
    simp only [start, entry, cpu_install]
  have good : Good g start i := by
    apply goodAt ok _ _ atPC hit
    · simp only [start, entry, cpu_install]; rfl
    · simp only [start, entry, cpu_install]; rfl
  refine ⟨verified good, ?_, ?_⟩
  · exact fun _ _ path => (good.steps path).1
  · intro file img parsed w before
    rw [bytes, List.length_map] at hit
    rw [((load_loaded (parse_check parsed) before).sealed _).fetch_eq w]
    exact hit

end Solver.EndToEnd.LinkedGraph
