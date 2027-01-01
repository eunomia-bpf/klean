import Solver.EndToEnd.LinkedPointer

/-! Write exclusion and bounds through internal direct jumps, on the original
executable store. Exclusion admits back edges; only a bound needs ranks. -/
namespace Solver.EndToEnd.LinkedRange
open Solver.Core Solver.Binary.Artifact Solver.Machine.Image X86
open Solver.EndToEnd.LinkedBlock Solver.EndToEnd.LinkedGraph

structure Extent where
  base : Nat
  size : Nat

/-- Use the entire symbol, independently of which boundaries were proposed. -/
def internal (e : Extent) (next : Val) : Node → Option Val
  | .scalar (.jump d) =>
    let dst := next + d
    if e.base ≤ dst.toNat ∧ dst.toNat < e.base + e.size then some dst else none
  | _ => none

def finish (e : Extent) (next : Val) (a : Node) : Bool :=
  a.done && (internal e next a).isNone

def successors (e : Extent) (P : Val → Bool) (next : Val) (a : Node) : Bool :=
  a.successors P next && match internal e next a with
  | some dst => canonical dst && P dst
  | none => true

theorem retire {e : Extent} {g : Table} {a : Node} {n : Nat} {c : Cpu}
    (live : c.stopped = false) (ok : a.checkAt g (c.rip + BitVec.ofNat 64 n) = true)
    (P : Val → Bool) (all : successors e P (c.rip + BitVec.ofNat 64 n) a = true)
    (more : finish e (c.rip + BitVec.ofNat 64 n) a = false) :
    (a.run n c).stopped = false ∧ P (a.run n c).rip = true := by
  obtain ⟨ordinary, jump⟩ := Bool.and_eq_true_iff.mp all
  cases h : internal e (c.rip + BitVec.ofNat 64 n) a with
  | none =>
    exact (Node.retire live ok P ordinary).2 (by simpa [finish, h] using more)
  | some dst =>
    rw [h] at jump
    obtain ⟨canon, hit⟩ := Bool.and_eq_true_iff.mp jump
    unfold internal at h
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    cases h
    simp only [Node.run, Action.run, Action.op, X86.step, live, Cpu.setRipChecked, canon]
    exact ⟨live, hit⟩

theorem successors_mono {e : Extent} {P Q : Val → Bool} {next : Val} {a : Node}
    (le : ∀ v, P v = true → Q v = true) (all : successors e P next a = true) :
    successors e Q next a = true := by
  obtain ⟨ordinary, jump⟩ := Bool.and_eq_true_iff.mp all
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · cases a with
    | scalar a =>
      simp only [Node.successors, Bool.or_eq_true] at ordinary ⊢
      exact ordinary.imp_right (le _)
    | branch cc d =>
      simp only [Node.successors, Bool.and_eq_true] at ordinary ⊢
      exact ⟨le _ ordinary.1, le _ ordinary.2⟩
  · split at jump <;> simp_all

variable {p : Platform} {i : CpuId} {g : Table} {e : Extent}

/-- Every successor inside the symbol is a checked boundary. -/
def closed (e : Extent) (g : Table) : Bool :=
  allNodes g fun _ next a => successors e (boundary g) next a

/-- One selected node keeps the graph invariant and the loaded store. -/
theorem keep {s : State p} {b : Solver.Isa.Jit.Bytes} {a : Node} (ok : LinkedGraph.Good g s i)
    (more : code s i ≠ [])
    (here : a.checkAt g ((cpu s i).rip + BitVec.ofNat 64 b.length) = true)
    (all : successors e (boundary g) ((cpu s i).rip + BitVec.ofNat 64 b.length) a = true) :
    let t := install s i (a.run b.length (cpu s i))
      (if finish e ((cpu s i).rip + BitVec.ofNat 64 b.length) a then [] else code s i)
    LinkedGraph.Good g t i ∧ (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory := by
  obtain ⟨ram, table, windows, ready⟩ := ok
  have live := (ready more).1
  have same := (Node.frame live here).1
  refine ⟨?_, by rw [cpu_install, same], by change mirror _ = _; rw [same, ram]⟩
  simp only [LinkedGraph.Good, cpu_install, code_install]
  refine ⟨rfl, table, by rw [same]; exact windows, fun ne => ?_⟩
  cases hd : finish e ((cpu s i).rip + BitVec.ofNat 64 b.length) a
  · exact retire live here (boundary g) all hd
  · simp [hd] at ne

theorem preserve {s t : State p} {l : Label} (ck : closed e g = true)
    (ok : LinkedGraph.Good g s i)
    (step : (LinkedGraph.machine p i g true (finish e)).step s l t) :
    LinkedGraph.Good g t i ∧ (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory ∧
      (LinkedGraph.machine p i g false (finish e)).step s l t := by
  obtain ⟨lifted, more, b, a, mem, dec, here, rfl⟩ := checked_step ok step
  have all := List.all_eq_true.mp ck _ mem
  simp only [dec] at all
  obtain ⟨good, same, ram⟩ := keep ok more here all
  exact ⟨good, same, ram, lifted⟩

def lift (p : Platform) (i : CpuId) (ck : closed e g = true) :
    ForwardSim (LinkedGraph.machine p i g true (finish e))
      (LinkedGraph.machine p i g false (finish e)) some where
  rel s t := LinkedGraph.Good g s i ∧ s = t
  sim := by
    rintro s l t _ ⟨ok, rfl⟩ step
    obtain ⟨next, _, _, lifted⟩ := preserve ck ok step
    exact ⟨_, Steps.single lifted, next, rfl⟩

/-- Safety only: a cycle may run forever. -/
def exclusion (p : Platform) (i : CpuId) (e : Extent) (g : Table) : Contract (platform p) where
  pre s := LinkedGraph.Good g s i
  post s := LinkedGraph.Good g s i ∧ (code s i ≠ [] →
    ∃ t, (LinkedGraph.machine p i g true (finish e)).step s .tau t)
  rely _ _ := True
  guarantee s t := (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory
  traceSafe _ := True

theorem excluded {s : State p} (ck : closed e g = true) (ok : LinkedGraph.Good g s i) :
    ContractSatisfied (LinkedGraph.machine p i g true (finish e)) s (exclusion p i e g) := by
  refine Solver.Binary.checked_execution ok
    (fun _ h => ⟨h, progressWith (finish e) h⟩) (fun _ => trivial) ?_
  intro u l t good step
  obtain ⟨next, mem, ram, _⟩ := preserve ck good step
  exact ⟨next, mem, ram⟩

abbrev Rank := Val → Nat

def lower (g : Table) (r : Rank) (pc dst : Val) : Bool :=
  boundary g dst && decide (0 < r dst ∧ r dst < r pc)

/-- Zero omits a node only when no positive node leads to it. -/
def checkRanks (e : Extent) (g : Table) (r : Rank) : Bool :=
  allNodes g fun pc next a =>
    r pc == 0 || successors e (lower g r pc) next a

variable {r : Rank}

def budget (r : Rank) (s : State p) (i : CpuId) : Nat :=
  if code s i = [] then 0 else r (cpu s i).rip

def Ready (g : Table) (r : Rank) (s : State p) (i : CpuId) : Prop :=
  LinkedGraph.Good g s i ∧ (code s i ≠ [] → 0 < r (cpu s i).rip)

theorem advance {s t : State p} {l : Label} (ck : checkRanks e g r = true)
    (ok : Ready g r s i) (step : (LinkedGraph.machine p i g true (finish e)).step s l t) :
    Ready g r t i ∧ budget r t i < budget r s i ∧ (cpu t i).mem = (cpu s i).mem ∧
      t.memory = s.memory ∧ (LinkedGraph.machine p i g false (finish e)).step s l t := by
  obtain ⟨lifted, more, b, a, mem, dec, here, rfl⟩ := checked_step ok.1 step
  have pos := ok.2 more
  have ranks := List.all_eq_true.mp ck _ mem
  simp only [dec, beq_iff_eq, Bool.or_eq_true] at ranks
  have down := ranks.resolve_left (Nat.ne_of_gt pos)
  obtain ⟨good, same, ram⟩ := keep ok.1 more here
    (successors_mono (fun _ h => (Bool.and_eq_true_iff.mp h).1) down)
  have next (hd : finish e ((cpu s i).rip + BitVec.ofNat 64 b.length) a = false) :=
    retire (ok.1.2.2.2 more).1 here (lower g r _) down hd
  simp only [lower, Bool.and_eq_true, decide_eq_true_eq] at next
  refine ⟨⟨good, ?_⟩, ?_, same, ram, lifted⟩ <;>
    simp only [budget, code_install, cpu_install, ite_eq_right more] <;>
    cases hd : finish e ((cpu s i).rip + BitVec.ofNat 64 b.length) a
  · exact fun _ => (next hd).2.2.1
  · exact fun ne => (ne rfl).elim
  · simpa only [Bool.false_eq_true, ite_false, ite_eq_right more] using (next hd).2.2.2
  · exact pos

def simulation (p : Platform) (i : CpuId) (ck : checkRanks e g r = true) :
    ForwardSim (LinkedGraph.machine p i g true (finish e))
      (LinkedGraph.machine p i g false (finish e)) some where
  rel s t := Ready g r s i ∧ s = t
  sim := by
    rintro s l t _ ⟨ok, rfl⟩ step
    obtain ⟨next, _, _, _, lifted⟩ := advance ck ok step
    exact ⟨_, Steps.single lifted, next, rfl⟩

def contract (p : Platform) (i : CpuId) (e : Extent) (g : Table) (r : Rank) (n : Nat) :
    Contract (platform p) where
  pre s := Ready g r s i ∧ budget r s i = n
  post s := Ready g r s i ∧ (code s i ≠ [] →
    ∃ t, (LinkedGraph.machine p i g true (finish e)).step s .tau t)
  rely _ _ := True
  guarantee s t := (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory
  traceSafe tr := tr.length ≤ n

theorem verified {s : State p} (ck : checkRanks e g r = true) (ok : Ready g r s i) :
    ContractSatisfied (LinkedGraph.machine p i g true (finish e)) s
      (contract p i e g r (budget r s i)) := by
  have inv := Reachable.invariant_induction (M := LinkedGraph.machine p i g true (finish e))
    (Inv := fun u => Ready g r u i) ok (fun _ _ _ h step => (advance ck h step).1)
  refine ⟨⟨ok, rfl⟩, ?_, fun t path =>
    ⟨inv t path, progressWith (finish e) (inv t path).1⟩, ?_⟩
  · intro u l t path step
    obtain ⟨_, _, same, ram, _⟩ := advance ck (inv u path) step
    exact ⟨same, ram⟩
  · intro tr t path
    change tr.length ≤ budget r s i
    clear inv
    induction path with
    | refl => exact Nat.zero_le _
    | step step _ ih =>
      obtain ⟨next, less, _⟩ := advance ck ok step
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih next) less)

def ranks (g : Table) (ns : List Nat) : Rank :=
  fun pc => (((g.map Prod.fst).zip ns).lookup pc).getD 0

structure Row where
  table : Nat
  symbol : Nat
  pc : Nat
  body : Block
  values : List Nat
  steps : Nat

def Row.extent (x : Row) : Extent := ⟨x.pc, x.body.flatten.length⟩
def Row.graph (x : Row) := layout (BitVec.ofNat 64 x.pc) x.body
def Row.rank (x : Row) := ranks x.graph x.values

def hasJump (e : Extent) (g : Table) : Bool :=
  g.any fun (pc, b) => match decodeNode b with
  | some a => (internal e (pc + BitVec.ofNat 64 b.length) a).isSome
  | none => false

/-- Bind the partition to an executable symbol and its file bytes. -/
def bound (f : File) (text : Mapping) (x : Row) : Bool :=
  let n := x.body.flatten.length
  decide (text.base ≤ x.pc ∧ x.pc + n ≤ text.base + text.len) &&
  f.function x.table x.symbol x.pc n &&
  (f.slice (text.off + (x.pc - text.base)) n).map UInt8.toBitVec == x.body.flatten &&
  LinkedGraph.accept x.pc x.body && hasJump x.extent x.graph

def inspect (f : File) (text : Mapping) (x : Row) : Bool :=
  bound f text x &&
  decide (x.values.length = x.body.length ∧ 0 < x.steps ∧ x.steps ≤ x.body.length ∧
    x.rank (BitVec.ofNat 64 x.pc) = x.steps) && checkRanks x.extent x.graph x.rank

def start {p : Platform} (x : Row) (img : Image) (prior : Mem) (s : State p) (i : CpuId) :
    State p :=
  let m := LinkedPointer.store img prior
  install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 x.pc, ms := none } x.body

theorem loaded_start {f : File} {img : Image} {text : Mapping} {x : Row}
    (parsed : parse f.bytes false = some img)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments) (ok : bound f text x = true)
    (prior : Mem) (p : Platform) (s : State p) (i : CpuId) :
    LinkedGraph.Good x.graph (start x img prior s i) i := by
  simp only [bound, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨lo, hi⟩, _⟩, eq⟩, accepted⟩, _⟩ := ok
  refine good_install s i _ accepted ?_
  rw [LinkedPointer.fetch_mirror,
    fetch_slice tv tm (LinkedPointer.store_loaded (parse_check parsed) prior) lo hi, eq]

/-- A loaded executable symbol, including its internal direct jumps. -/
def Receipt (f : File) (img : Image) (x : Row) : Prop :=
  parse f.bytes false = some img ∧ f.function x.table x.symbol x.pc x.body.flatten.length = true ∧
  hasJump x.extent x.graph = true ∧
  ∀ prior, let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : State p) (i : CpuId),
      let start := install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 x.pc, ms := none } x.body
      let exec := LinkedGraph.machine p i x.graph true (finish x.extent)
      ContractSatisfied exec start (contract p i x.extent x.graph x.rank x.steps) ∧
      ∀ tr t, Steps exec start tr t →
        Steps (LinkedGraph.machine p i x.graph false (finish x.extent)) start (mapTrace some tr) t

theorem replay {f : File} {img : Image} {text : Mapping} {x : Row}
    (parsed : parse f.bytes false = some img)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : inspect f text x = true) : Receipt f img x := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨bind, _, pos, _, rank⟩, ck⟩ := ok
  have parts := bind
  simp only [bound, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨_, sym⟩, _⟩, accepted⟩, jump⟩ := parts
  refine ⟨parsed, sym, jump, fun prior => ?_⟩
  refine ⟨LinkedPointer.store_loaded (parse_check parsed) prior, ?_⟩
  intro p s i first exec
  have ready : Ready x.graph x.rank first i := by
    refine ⟨loaded_start parsed tv tm bind prior p s i, ?_⟩
    simp only [first, cpu_install, rank]
    exact fun _ => pos
  have cost : budget x.rank first i = x.steps := by
    have ne : x.body ≠ [] := by intro h; simp [LinkedGraph.accept, h] at accepted
    simp [budget, first, ne, rank]
  refine ⟨cost ▸ verified ck ready, ?_⟩
  intro tr t path
  obtain ⟨_, graph, _, rfl⟩ := (simulation p i ck).sound_steps path (s₂ := first) ⟨ready, rfl⟩
  exact graph

/-- Bounds fields of the row are unused; no termination is claimed. -/
def inspectExclusion (f : File) (text : Mapping) (x : Row) : Bool :=
  bound f text x && closed x.extent x.graph

def Excludes (f : File) (img : Image) (x : Row) : Prop :=
  parse f.bytes false = some img ∧ f.function x.table x.symbol x.pc x.body.flatten.length = true ∧
  hasJump x.extent x.graph = true ∧
  ∀ prior, Loaded img (mirror (LinkedPointer.store img prior)) ∧
    ∀ (p : Platform) (s : State p) (i : CpuId),
      let first := start x img prior s i
      let exec := LinkedGraph.machine p i x.graph true (finish x.extent)
      ContractSatisfied exec first (exclusion p i x.extent x.graph) ∧
      ∀ tr t, Steps exec first tr t →
        Steps (LinkedGraph.machine p i x.graph false (finish x.extent)) first (mapTrace some tr) t

theorem replayExclusion {f : File} {img : Image} {text : Mapping} {x : Row}
    (parsed : parse f.bytes false = some img)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : inspectExclusion f text x = true) : Excludes f img x := by
  obtain ⟨bind, ck⟩ := Bool.and_eq_true_iff.mp ok
  have parts := bind
  simp only [bound, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨_, sym⟩, _⟩, _⟩, jump⟩ := parts
  refine ⟨parsed, sym, jump, fun prior => ?_⟩
  refine ⟨LinkedPointer.store_loaded (parse_check parsed) prior, ?_⟩
  intro p s i first exec
  have ready := loaded_start parsed tv tm bind prior p s i
  refine ⟨excluded ck ready, ?_⟩
  intro tr t path
  obtain ⟨_, graph, _, rfl⟩ := (lift p i ck).sound_steps path (s₂ := first) ⟨ready, rfl⟩
  exact graph

end Solver.EndToEnd.LinkedRange
