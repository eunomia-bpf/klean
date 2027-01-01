import Solver.EndToEnd.LinkedPointer

/-! Bounds through internal direct jumps, on the original executable store. -/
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

abbrev Rank := Val → Nat

def lower (g : Table) (r : Rank) (pc dst : Val) : Bool :=
  boundary g dst && decide (0 < r dst ∧ r dst < r pc)

/-- Select by address so all spans at a live RIP remain subject to checking. -/
def selected (g : Table) (r : Rank) : Table :=
  g.filter fun node => 0 < r node.1

/-- All continuations, including internal jumps, stay in the selected table. -/
def checkRanks (e : Extent) (g : Table) (r : Rank) : Bool :=
  allNodes (selected g r) fun pc next a =>
    successors e (lower (selected g r) r pc) next a

variable {p : Platform} {i : CpuId} {g : Table} {e : Extent} {r : Rank}

def budget (r : Rank) (s : State p) (i : CpuId) : Nat :=
  if code s i = [] then 0 else r (cpu s i).rip

def Ready (g : Table) (r : Rank) (s : State p) (i : CpuId) : Prop :=
  LinkedGraph.Good (selected g r) s i ∧ (code s i ≠ [] → 0 < r (cpu s i).rip)

/-- At a live ranked PC the entire partition and its restriction allow
exactly the same steps, even before ruling out failed fetches. -/
theorem step_iff {s t : State p} {l : Label} (ok : Ready g r s i) (concrete : Bool) :
    (LinkedGraph.machine p i g concrete (finish e)).step s l t ↔
    (LinkedGraph.machine p i (selected g r) concrete (finish e)).step s l t := by
  constructor
  · rintro ⟨label, more, b, mem, run⟩
    exact ⟨label, more, b, List.mem_filter.mpr ⟨mem, decide_eq_true (ok.2 more)⟩, run⟩
  · rintro ⟨label, more, b, mem, run⟩
    exact ⟨label, more, b, (List.mem_filter.mp mem).1, run⟩

theorem advance {s t : State p} {l : Label} (ck : checkRanks e g r = true)
    (ok : Ready g r s i) (step : (LinkedGraph.machine p i g true (finish e)).step s l t) :
    Ready g r t i ∧ budget r t i < budget r s i ∧ (cpu t i).mem = (cpu s i).mem ∧
      t.memory = s.memory ∧ (LinkedGraph.machine p i g false (finish e)).step s l t := by
  obtain ⟨lifted, more, b, a, mem, dec, here, rfl⟩ :=
    checked_step ok.1 ((step_iff ok true).mp step)
  have pos := ok.2 more
  have ranks := List.all_eq_true.mp ck _ mem
  simp only [dec] at ranks
  obtain ⟨ram, table, windows, ready⟩ := ok.1
  have live := (ready more).1
  have same := (Node.frame live here).1
  have ram' : mirror (a.run b.length (cpu s i)).mem = s.memory := by rw [same, ram]
  have next (hd : finish e ((cpu s i).rip + BitVec.ofNat 64 b.length) a = false) :=
    retire live here _ ranks hd
  simp only [lower, Bool.and_eq_true, decide_eq_true_eq] at next
  refine ⟨?_, ?_, by rw [cpu_install, same], ram', (step_iff ok false).mpr lifted⟩ <;>
    simp only [Ready, LinkedGraph.Good, budget, code_install, cpu_install, ite_eq_right more] <;>
    cases hd : finish e ((cpu s i).rip + BitVec.ofNat 64 b.length) a
  · specialize next hd
    exact ⟨⟨rfl, table, by rw [same]; exact windows, fun _ => ⟨next.1, next.2.1⟩⟩,
      fun _ => next.2.2.1⟩
  · exact ⟨⟨rfl, table, by rw [same]; exact windows, fun ne => (ne rfl).elim⟩,
      fun ne => (ne rfl).elim⟩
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
    ⟨inv t path, fun more => ?_⟩, ?_⟩
  · intro u l t path step
    obtain ⟨_, _, same, ram, _⟩ := advance ck (inv u path) step
    exact ⟨same, ram⟩
  · obtain ⟨u, step⟩ := progressWith (finish e) (inv t path).1 more
    exact ⟨u, (step_iff (inv t path) true).mpr step⟩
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

def acceptRanked (pc : Nat) (xs : Block) (r : Rank) : Bool :=
  let active := selected (layout (BitVec.ofNat 64 pc) xs) r
  decide (pc + xs.flatten.length ≤ 2^64) && xs.all (fun b => !b.isEmpty) &&
    boundary active (BitVec.ofNat 64 pc) && checkTable active

def inspect (f : File) (text : Mapping) (x : Row) : Bool :=
  let n := x.body.flatten.length
  decide (text.base ≤ x.pc ∧ x.pc + n ≤ text.base + text.len) &&
  f.function x.table x.symbol x.pc n &&
  (f.slice (text.off + (x.pc - text.base)) n).map UInt8.toBitVec == x.body.flatten &&
  acceptRanked x.pc x.body x.rank && hasJump x.extent x.graph &&
  decide (x.values.length = x.body.length ∧ 0 < x.steps ∧ x.steps ≤ x.body.length ∧
    x.rank (BitVec.ofNat 64 x.pc) = x.steps) && checkRanks x.extent x.graph x.rank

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
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨lo, hi⟩, sym⟩, eq⟩, accepted⟩, jump⟩, _, pos, _, rank⟩, ck⟩ := ok
  refine ⟨parsed, sym, jump, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, ?_⟩
  intro p s i start exec
  have ready : Ready x.graph x.rank start i := by
    obtain ⟨before, table⟩ := Bool.and_eq_true_iff.mp accepted
    have entryPC := (Bool.and_eq_true_iff.mp before).2
    simp only [start, Ready, LinkedGraph.Good, cpu_install, code_install, rank]
    refine ⟨⟨rfl, table, ?_, fun _ => ⟨rfl, entryPC⟩⟩, fun _ => pos⟩
    intro addr b mem
    refine windows (c := { cpu s i with mem := LinkedPointer.store img prior })
      (pc := BitVec.ofNat 64 x.pc) (xs := x.body) ?_ addr b
      (List.mem_filter.mp mem).1
    dsimp only
    rw [LinkedPointer.fetch_mirror, fetch_slice tv tm loaded lo hi, eq]
  have cost : budget x.rank start i = x.steps := by
    have ne : x.body ≠ [] := by
      intro h
      simp [acceptRanked, h, layout, selected, boundary] at accepted
    simp [budget, start, ne, rank]
  refine ⟨cost ▸ verified ck ready, ?_⟩
  intro tr t path
  obtain ⟨_, graph, _, rfl⟩ := (simulation p i ck).sound_steps path (s₂ := start) ⟨ready, rfl⟩
  exact graph

end Solver.EndToEnd.LinkedRange
