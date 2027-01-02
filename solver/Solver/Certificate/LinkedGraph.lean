import Solver.Certificate.LinkedBlock

/-! Sequential write exclusion over linked x86-64 control flow. By default both
arms must land at checked boundaries. A range can also end on a taken
external branch. Back edges need no unrolling. -/
namespace Solver.EndToEnd.LinkedGraph
open Solver.Binary.LinkedCfg Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock
open Solver.Isa.Jit.Expansion.X64 (fetch)

abbrev Table := List (Val × Bytes)

def layout (pc : Val) : Block → Table
  | [] => []
  | b :: bs => (pc, b) :: layout (pc + BitVec.ofNat 64 b.length) bs

def boundary (g : Table) (pc : Val) : Bool :=
  g.any fun node => node.1 == pc

theorem boundary_iff {g : Table} {pc : Val} :
    boundary g pc = true ↔ ∃ b, (pc, b) ∈ g := by
  simp [boundary, Prod.exists]

inductive Node where
  | scalar (a : Action)
  | branch (cc : Cc) (disp : Val)

def Node.op : Node → Op
  | .scalar a => a.op
  | .branch cc d => .jcc cc d

def decodeNode := decodeWith (fun
  | .jcc cc d => some (.branch cc d)
  | op => (LinkedBlock.classify op).map Node.scalar) Node.op

/-- Quantify over exactly the continuations inside this invocation. -/
def Node.successors (P : Val → Bool) (next : Val) : Node → Bool
  | .scalar a => a.terminal || P next
  | .branch _ d => P next && P (next + d)

/-- Compare the fall-through address with the actual successor. -/
abbrev Cut := Val → Val → Bool

def Node.checkAt (g : Table) (next : Val) (a : Node) (cut : Cut := fun _ _ => false) : Bool :=
  a.successors (fun dst => if cut next dst then true else boundary g dst) next && match a with
  | .scalar x => !x.op.lockIllegal
  | .branch _ d => canonical (next + d)

/-- Keep failed decodes in the table so a universal check cannot skip them.
The rank search can reuse this table through every propagation round. -/
def decoded (g : Table) := g.map fun (pc, b) => (pc, pc + BitVec.ofNat 64 b.length, decodeNode b)

def allNodes (g : Table) (P : Val → Val → Node → Bool) : Bool :=
  g.all fun (pc, b) => match decodeNode b with
    | none => false
    | some a => P pc (pc + BitVec.ofNat 64 b.length) a

def checkTable (g : Table) (cut : Cut := fun _ _ => false) : Bool :=
  (decoded g).all fun (_, next, op) => op.any fun a => a.checkAt g next cut

def Node.run (n : Nat) (c : Cpu) : Node → Cpu
  | .scalar a => a.run n c
  | .branch cc d => X86.step ⟨.jcc cc d, n⟩ c

def Node.done : Node → Bool
  | .scalar a => a.terminal
  | .branch .. => false

variable {cut : Cut}

theorem Node.retire {g : Table} {a : Node} {n : Nat} {c : Cpu} (live : c.stopped = false)
    (ok : a.checkAt g (c.rip + BitVec.ofNat 64 n) cut = true) (P : Val → Bool)
    (all : a.successors P (c.rip + BitVec.ofNat 64 n) = true) :
    (a.run n c).mem = c.mem ∧ (a.done = false →
      (a.run n c).stopped = false ∧ P (a.run n c).rip = true) := by
  have legal := (Bool.and_eq_true_iff.mp ok).2
  cases a with
  | scalar a =>
    obtain ⟨same, next⟩ := a.frame n c live (by simpa only [Bool.not_eq_true'] using legal)
    refine ⟨same, fun more => ?_⟩
    change a.terminal = false at more
    obtain ⟨rip, alive⟩ := next more
    exact ⟨alive, by simpa [successors, run, rip, more] using all⟩
  | branch cc d =>
    obtain ⟨fall, taken⟩ := Bool.and_eq_true_iff.mp all
    have canon : canonical (c.rip + BitVec.ofNat 64 n + d) = true := legal
    have lock : (Op.jcc cc d).lockIllegal = false := rfl
    simp only [run, X86.step, live, lock, Bool.false_eq_true, ite_false]
    split
    · simp only [Cpu.setRipChecked, canon, ite_true]
      exact ⟨trivial, fun _ => ⟨live, taken⟩⟩
    · exact ⟨rfl, fun _ => ⟨live, fall⟩⟩

theorem Node.frame {g : Table} {a : Node} {n : Nat} {c : Cpu} (live : c.stopped = false)
    (ok : a.checkAt g (c.rip + BitVec.ofNat 64 n) = true) :
    (a.run n c).mem = c.mem ∧ (a.done = false →
      (a.run n c).stopped = false ∧ boundary g (a.run n c).rip = true) := by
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
      retireAt decodeNode (cpu s i) b concrete (fun a =>
        let next := (cpu s i).rip + BitVec.ofNat 64 b.length
        let c := a.run b.length (cpu s i)
        install s i c (if finish next a then [] else if cut next c.rip then [] else code s i)) t

theorem Good.node {s : State p} (ok : Good g s i cut) {b : Bytes} (mem : ((cpu s i).rip, b) ∈ g) :
    ∃ a, decodeNode b = some a ∧ a.checkAt g ((cpu s i).rip + BitVec.ofNat 64 b.length) cut = true := by
  simpa only [Option.any_eq_true] using List.all_eq_true.mp ok.2.1 _ (List.mem_map_of_mem mem)

/-- The concrete step selects a checked node at the current RIP. The
same witness drives the lifted step, memory frame, and progress bound. -/
theorem checked_step {finish : Val → Node → Bool} {s t : State p} {l : Label} (ok : Good g s i cut)
    (step : (machine p i g true finish cut).step s l t) :
    (machine p i g false finish cut).step s l t ∧ code s i ≠ [] ∧
    ∃ b a, ((cpu s i).rip, b) ∈ g ∧ decodeNode b = some a ∧
      a.checkAt g ((cpu s i).rip + BitVec.ofNat 64 b.length) cut = true ∧
      t = install s i (a.run b.length (cpu s i))
        (if finish ((cpu s i).rip + BitVec.ofNat 64 b.length) a then []
         else if cut ((cpu s i).rip + BitVec.ofNat 64 b.length) (a.run b.length (cpu s i)).rip
           then [] else code s i) := by
  obtain ⟨rfl, more, b, mem, run⟩ := step
  obtain ⟨a, dec, here⟩ := ok.node mem
  have hit := ok.2.2.1 _ _ mem
  have eq := (retire_iff hit dec).mp run
  exact ⟨⟨rfl, more, b, mem, (retire_iff hit dec).mpr eq⟩, more, b, a, mem, dec, here, eq⟩

theorem advance {s t : State p} {l : Label} (ok : Good g s i cut)
    (step : (machine p i g true (cut := cut)).step s l t) :
    Good g t i cut ∧ (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory ∧
      (machine p i g false (cut := cut)).step s l t := by
  obtain ⟨lifted, more, b, a, _, _, here, rfl⟩ := checked_step ok step
  obtain ⟨same, next⟩ := Node.retire (ok.2.2.2 more).1 here _ (Bool.and_eq_true_iff.mp here).1
  refine ⟨?_, by rw [cpu_install, same], (congrArg mirror same).trans ok.1.symm, lifted⟩
  simp only [Good, cpu_install, code_install]
  refine ⟨rfl, ok.2.1, by rw [same]; exact ok.2.2.1, fun ne => ?_⟩
  split at ne <;> try contradiction
  next active =>
    split at ne <;> try contradiction
    next inside => simpa [inside] using next (Bool.eq_false_iff.mpr active)

theorem progressWith (finish : Val → Node → Bool) {s : State p} (ok : Good g s i cut)
    (more : code s i ≠ []) :
    ∃ t, (machine p i g true finish cut).step s .tau t := by
  obtain ⟨b, mem⟩ := boundary_iff.mp (ok.2.2.2 more).2
  obtain ⟨a, dec, _⟩ := ok.node mem
  exact ⟨_, rfl, more, b, mem, (retire_iff (ok.2.2.1 _ _ mem) dec).mpr rfl⟩

theorem progress {s : State p} (ok : Good g s i cut) (more : code s i ≠ []) :
    ∃ t, (machine p i g true (cut := cut)).step s .tau t :=
  progressWith (fun _ => Node.done) ok more

theorem rule (p : Platform) (i : CpuId) (g : Table) (cut : Cut := fun _ _ => false) :
    Rule (machine p i g true (cut := cut)) (machine p i g false (cut := cut))
      (fun s => Good g s i cut) (LinkedBlock.frame i) := by
  intro s l t ok step
  obtain ⟨next, mem, ram, lifted⟩ := advance ok step
  exact ⟨next, ⟨mem, ram⟩, lifted⟩

def simulation (p : Platform) (i : CpuId) (g : Table) (cut : Cut := fun _ _ => false) :=
  (rule p i g cut).simulation

def contract (p : Platform) (i : CpuId) (g : Table) (cut : Cut := fun _ _ => false) : Contract (platform p) :=
  ⟨fun s => Good g s i cut, fun s => Good g s i cut ∧
    (code s i ≠ [] → ∃ t, (machine p i g true (cut := cut)).step s .tau t),
    fun _ _ => True, LinkedBlock.frame i, fun _ => True⟩

theorem verified {s : State p} (ok : Good g s i cut) :
    ContractSatisfied (machine p i g true (cut := cut)) s (contract p i g cut) :=
  (rule p i g cut).verified ok ok (fun _ h => ⟨h, progress h⟩) (fun _ _ _ => trivial)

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

/-- Every successor of the node at `pc` lies strictly above it. -/
def Node.forward (pc next : Val) : Node → Bool :=
  Node.successors (fun dst => decide (pc.toNat < dst.toNat)) next

def forwardTable (g : Table) : Bool := allNodes g Node.forward

theorem Node.ascends {g : Table} {a : Node} {n : Nat} {c : Cpu} {pc : Val}
    (live : c.stopped = false) (ok : a.checkAt g (c.rip + BitVec.ofNat 64 n) = true)
    (up : a.forward pc (c.rip + BitVec.ofNat 64 n) = true) (more : a.done = false) :
    pc.toNat < (a.run n c).rip.toNat := by
  exact of_decide_eq_true (((Node.retire live ok (fun dst => decide (pc.toNat < dst.toNat))
    up).2 more).2)

private theorem countP_lt {α : Type} {P Q : α → Bool} {xs : List α} {x : α} (mem : x ∈ xs)
    (imp : ∀ y, Q y = true → P y = true) (hit : P x = true) (miss : Q x = false) :
    xs.countP Q < xs.countP P := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem mem
  have mono (ys : List α) : ys.countP Q ≤ ys.countP P := List.countP_mono_left fun y _ => imp y
  simp only [List.countP_append, List.countP_cons, hit, miss, Bool.false_eq_true, ite_true, ite_false]
  have left := mono l
  have right := mono r
  omega

/-- Nodes at or above RIP, or none once the range has exited. -/
def remaining (g : Table) (s : State p) (i : CpuId) : Nat :=
  if code s i = [] then 0 else g.countP fun node => (cpu s i).rip.toNat ≤ node.1.toNat

theorem remaining_step {s t : State p} {l : Label} (ok : Good g s i)
    (up : forwardTable g = true) (step : (machine p i g true).step s l t) :
    remaining g t i < remaining g s i := by
  obtain ⟨_, more, b, a, mem, dec, here, rfl⟩ := checked_step ok step
  have rises := List.all_eq_true.mp up _ mem
  simp only [dec] at rises
  have positive : 0 < g.countP fun node => (cpu s i).rip.toNat ≤ node.1.toNat :=
    List.countP_pos_iff.mpr ⟨_, mem, by simp⟩
  simp only [remaining, code_install, cpu_install, ite_eq_right more]
  cases hd : a.done
  · simp only [Bool.false_eq_true, ite_false, ite_eq_right more]
    have above := Node.ascends (ok.2.2.2 more).1 here rises hd
    refine countP_lt mem (fun node le => ?_) (by simp) (by simpa using above)
    simp only [decide_eq_true_eq] at le ⊢
    omega
  · simpa only [ite_true] using positive

theorem Good.forward_steps {s t : State p} {tr : Trace} (ok : Good g s i)
    (up : forwardTable g = true) (path : Steps (machine p i g true) s tr t) :
    Good g t i ∧ tr.length + remaining g t i ≤ remaining g s i ∧ t.memory = s.memory := by
  have bound := (rule p i g).ranked (fun u => remaining g u i)
    (fun _ _ _ good step => remaining_step good up step) ok path
  refine ⟨((rule p i g).replay ok path).2, bound, ?_⟩
  exact (Steps.invariant_induction (Inv := fun u => Good g u i ∧ u.memory = s.memory)
    (fun _ _ _ h step => ⟨(advance h.1 step).1, (advance h.1 step).2.2.1.trans h.2⟩)
    path ⟨ok, rfl⟩).2

/-- Upper bound and progress from any state with the checked instruction windows. -/
def BoundedFrom (g : Table) (s : State p) (i : CpuId) : Prop :=
  ∀ (tr : Trace) (t : State p), Steps (machine p i g true) s tr t →
    tr.length ≤ g.length ∧ t.memory = s.memory ∧
    (code t i ≠ [] → ∃ l u, (machine p i g true).step t l u)

theorem Good.bounded {s : State p} (ok : Good g s i) (up : forwardTable g = true) :
    BoundedFrom g s i := by
  intro tr t path
  obtain ⟨good, count, ram⟩ := ok.forward_steps up path
  have start : remaining g s i ≤ g.length := by
    unfold remaining
    split
    · exact Nat.zero_le _
    · exact List.countP_le_length
  refine ⟨by omega, ram, fun more => ?_⟩
  obtain ⟨u, step⟩ := progress good more
  exact ⟨.tau, u, step⟩

abbrev Rank := Val → Nat

def lower (g : Table) (r : Rank) (pc dst : Val) : Bool :=
  boundary g dst && decide (0 < r dst ∧ r dst < r pc)

def ranks (g : Table) (ns : List Nat) : Rank :=
  fun pc => (((g.map Prod.fst).zip ns).lookup pc).getD 0

def budget (r : Rank) (s : State p) (i : CpuId) : Nat :=
  if code s i = [] then 0 else r (cpu s i).rip

/-- Backward edges may lower the rank. RET and direct JMP stay exits.
Zero omits a node only when no positive node leads to it. -/
def rankedTable (g : Table) (r : Rank) : Bool :=
  allNodes g fun pc next a => r pc == 0 || a.successors (lower g r pc) next

def Ranked (g : Table) (r : Rank) (s : State p) (i : CpuId) : Prop :=
  Good g s i ∧ (code s i ≠ [] → 0 < r (cpu s i).rip)

theorem ranked_step {r : Rank} {s t : State p} {l : Label} (ck : rankedTable g r = true)
    (ok : Ranked g r s i) (step : (machine p i g true).step s l t) :
    Ranked g r t i ∧ budget r t i < budget r s i := by
  have good := (advance ok.1 step).1
  obtain ⟨_, more, b, a, mem, dec, here, rfl⟩ := checked_step ok.1 step
  have pos := ok.2 more
  have checked := List.all_eq_true.mp ck _ mem
  simp only [dec, beq_iff_eq, Bool.or_eq_true] at checked
  have below (hd : a.done = false) :=
    ((Node.retire (ok.1.2.2.2 more).1 here (lower g r (cpu s i).rip)
      (checked.resolve_left (Nat.ne_of_gt pos))).2 hd).2
  simp only [lower, Bool.and_eq_true, decide_eq_true_eq] at below
  refine ⟨⟨good, ?_⟩, ?_⟩ <;>
    simp only [budget, code_install, cpu_install, ite_eq_right more] <;>
    cases hd : a.done
  · exact fun _ => (below hd).2.1
  · exact fun ne => (ne rfl).elim
  · simpa only [Bool.false_eq_true, ite_false, ite_eq_right more] using (below hd).2.2
  · exact pos

theorem rankedRule {r : Rank} (p : Platform) (i : CpuId) (ck : rankedTable g r = true) :
    Rule (machine p i g true) (machine p i g false) (fun s => Ranked g r s i)
      (LinkedBlock.frame i) := by
  intro s l t ok step
  obtain ⟨_, mem, ram, lifted⟩ := advance ok.1 step
  exact ⟨(ranked_step ck ok step).1, ⟨mem, ram⟩, lifted⟩

/-- A decreasing rank bounds a graph whose layout is not monotone. -/
theorem Good.rankedBounded {r : Rank} {s : State p} (ok : Good g s i)
    (ck : rankedTable g r = true) (pos : 0 < r (cpu s i).rip)
    (fits : r (cpu s i).rip ≤ g.length) : BoundedFrom g s i := by
  intro tr t path
  have start : Ranked g r s i := ⟨ok, fun _ => pos⟩
  have below : tr.length + budget r t i ≤ budget r s i :=
    (rankedRule p i ck).ranked (fun u => budget r u i)
      (fun _ _ _ h step => (ranked_step ck h step).2) start path
  have entry : budget r s i ≤ g.length := by
    unfold budget
    split
    · exact Nat.zero_le _
    · exact fits
  have final := (Steps.invariant_induction (Inv := fun u => Good g u i ∧ u.memory = s.memory)
    (fun _ _ _ h step => ⟨(advance h.1 step).1, (advance h.1 step).2.2.1.trans h.2⟩)
    path ⟨ok, rfl⟩)
  refine ⟨by omega, final.2, fun more => ?_⟩
  obtain ⟨u, step⟩ := progress final.1 more
  exact ⟨.tau, u, step⟩

theorem layout_length (pc : Val) (xs : Block) : (layout pc xs).length = xs.length := by
  induction xs generalizing pc <;> simp [layout, *]


/-! Replay a conditional graph over the concrete bytes of its loaded image. -/
open Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock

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
  exact ⟨verified good, fun _ _ path => ((rule p i g).replay good path).1,
    fun _ _ parsed w => entry_loaded bound bytes s i parsed w⟩

/-- Every execution from the entry retires at most `xs.length` instructions,
preserves memory, and can step while the range has not exited. -/
def Bounded (pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId) (tr : Trace) (t : State p),
    let g := layout (BitVec.ofNat 64 pc) xs
    Steps (machine p i g true) (entry s i pc xs) tr t →
    tr.length ≤ xs.length ∧ t.memory = (entry s i pc xs).memory ∧
    (code t i ≠ [] → ∃ l u, (machine p i g true).step t l u)

theorem Receipt.bounded {pc : Nat} {raw : List UInt8} {xs : Block}
    (receipt : Receipt pc raw xs)
    (up : forwardTable (layout (BitVec.ofNat 64 pc) xs) = true) : Bounded pc xs := by
  intro p s i tr t g path
  have ok : Good g (entry s i pc xs) i := (receipt.2.2 p s i).1.initPre
  obtain ⟨count, rest⟩ := ok.bounded up tr t path
  exact ⟨Nat.le_trans count (Nat.le_of_eq (layout_length ..)), rest⟩

/-- The entry rank must be positive and at most the instruction count. -/
def rankCheck (pc : Nat) (xs : Block) (ns : List Nat) : Bool :=
  let g := layout (BitVec.ofNat 64 pc) xs
  let r := ranks g ns
  rankedTable g r && decide (0 < r (BitVec.ofNat 64 pc) ∧ r (BitVec.ofNat 64 pc) ≤ xs.length)

theorem Receipt.rankedBounded {pc : Nat} {raw : List UInt8} {xs : Block} {ns : List Nat}
    (receipt : Receipt pc raw xs) (ck : rankCheck pc xs ns = true) : Bounded pc xs := by
  intro p s i tr t g path
  simp only [rankCheck, Bool.and_eq_true, decide_eq_true_eq] at ck
  have ok : Good g (entry s i pc xs) i := (receipt.2.2 p s i).1.initPre
  have rip : (cpu (entry s i pc xs) i).rip = BitVec.ofNat 64 pc := by
    simp only [entry, cpu_install]
  have count := ok.rankedBounded ck.1 (rip.symm ▸ ck.2.1)
    (by rw [rip, layout_length]; exact ck.2.2) tr t path
  exact ⟨Nat.le_trans count.1 (Nat.le_of_eq (layout_length ..)), count.2⟩
end Solver.EndToEnd.LinkedGraph
