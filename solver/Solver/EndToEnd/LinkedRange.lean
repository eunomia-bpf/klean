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

/-- Zero omits a node only when no positive node leads to it. -/
def checkRanks (e : Extent) (g : Table) (r : Rank) : Bool :=
  allNodes g fun pc next a =>
    r pc == 0 || successors e (lower g r pc) next a

variable {p : Platform} {i : CpuId} {g : Table} {e : Extent} {r : Rank}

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
  obtain ⟨ram, table, windows, ready⟩ := ok.1
  have live := (ready more).1
  have same := (Node.frame live here).1
  have ram' : mirror (a.run b.length (cpu s i)).mem = s.memory := by rw [same, ram]
  have next (hd : finish e ((cpu s i).rip + BitVec.ofNat 64 b.length) a = false) :=
    retire live here (lower g r _) (ranks.resolve_left (Nat.ne_of_gt pos)) hd
  simp only [lower, Bool.and_eq_true, decide_eq_true_eq] at next
  refine ⟨?_, ?_, by rw [cpu_install, same], ram', lifted⟩ <;>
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

/-- Every successor spends one unit, and only RET or an external JMP spends
the last one. Zero omits a node, as in `checkRanks`. -/
def checkExact (e : Extent) (g : Table) (r : Rank) : Bool :=
  allNodes g fun pc next a =>
    r pc == 0 || (successors e (fun dst => lower g r pc dst && r dst + 1 == r pc) next a &&
      (!finish e next a || r pc == 1))

theorem exact_ranks (ck : checkExact e g r = true) : checkRanks e g r = true := by
  refine List.all_eq_true.mpr fun node mem => ?_
  have here := List.all_eq_true.mp ck node mem
  obtain ⟨pc, b⟩ := node
  cases dec : decodeNode b with
  | none => simp [dec] at here
  | some a =>
    simp only [dec, Bool.or_eq_true, Bool.and_eq_true] at here ⊢
    refine here.imp_right fun ⟨all, _⟩ => ?_
    have weaken : ∀ dst, (lower g r pc dst && r dst + 1 == r pc) = true →
        lower g r pc dst = true := fun _ h => (Bool.and_eq_true_iff.mp h).1
    obtain ⟨ordinary, jump⟩ := Bool.and_eq_true_iff.mp all
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · cases a with
      | scalar x =>
        simp only [Node.successors, Bool.or_eq_true] at ordinary ⊢
        exact ordinary.imp_right (weaken _)
      | branch cc d =>
        obtain ⟨fall, taken⟩ := Bool.and_eq_true_iff.mp ordinary
        exact Bool.and_eq_true_iff.mpr ⟨weaken _ fall, weaken _ taken⟩
    · cases h : internal e (pc + BitVec.ofNat 64 b.length) a with
      | none => rfl
      | some dst =>
        rw [h] at jump
        obtain ⟨canon, hit⟩ := Bool.and_eq_true_iff.mp jump
        exact Bool.and_eq_true_iff.mpr ⟨canon, weaken _ hit⟩

/-- One graph step spends exactly one unit of the entry rank. -/
theorem spend {s t : State p} {l : Label} (ck : checkExact e g r = true)
    (ok : Ready g r s i) (step : (LinkedGraph.machine p i g true (finish e)).step s l t) :
    budget r t i + 1 = budget r s i := by
  obtain ⟨_, more, b, a, mem, dec, here, rfl⟩ := checked_step ok.1 step
  have pos := ok.2 more
  have ranks := List.all_eq_true.mp ck _ mem
  simp only [dec, beq_iff_eq, Bool.or_eq_true] at ranks
  obtain ⟨all, last⟩ := Bool.and_eq_true_iff.mp (ranks.resolve_left (Nat.ne_of_gt pos))
  have live := (ok.1.2.2.2 more).1
  simp only [budget, code_install, cpu_install, ite_eq_right more]
  cases hd : finish e ((cpu s i).rip + BitVec.ofNat 64 b.length) a
  · have next := (retire live here _ all hd).2
    simp only [Bool.and_eq_true, beq_iff_eq] at next
    simpa only [Bool.false_eq_true, ite_false, ite_eq_right more] using next.2
  · simp only [hd, Bool.not_true, Bool.false_or, beq_iff_eq] at last
    simpa only [ite_true, Nat.zero_add] using last.symm

/-- Each execution has spent as many units as it has steps. -/
theorem spent {s t : State p} {tr : List Label} (ck : checkExact e g r = true)
    (ok : Ready g r s i)
    (path : Steps (LinkedGraph.machine p i g true (finish e)) s tr t) :
    Ready g r t i ∧ tr.length + budget r t i = budget r s i := by
  induction path with
  | refl => exact ⟨ok, Nat.zero_add _⟩
  | step step _ ih =>
    obtain ⟨next, _⟩ := advance (exact_ranks ck) ok step
    obtain ⟨last, count⟩ := ih next
    have one := spend ck ok step
    refine ⟨last, ?_⟩
    simp only [List.length_cons]
    omega

/-- The invocation has ended exactly when the whole entry rank is spent. -/
theorem completed_iff {s t : State p} {tr : List Label} (ck : checkExact e g r = true)
    (ok : Ready g r s i)
    (path : Steps (LinkedGraph.machine p i g true (finish e)) s tr t) :
    code t i = [] ↔ tr.length = budget r s i := by
  obtain ⟨last, count⟩ := spent ck ok path
  constructor
  · intro done
    have zero : budget r t i = 0 := by simp [budget, done]
    omega
  · intro full
    refine Classical.byContradiction fun more => ?_
    have pos := last.2 more
    have left : budget r t i = r (cpu t i).rip := by simp [budget, more]
    omega

/-- Progress and the spent rank together reach the end, so the exact length
is not vacuous. -/
theorem completes {s : State p} (ck : checkExact e g r = true) (ok : Ready g r s i) :
    ∃ tr t, Steps (LinkedGraph.machine p i g true (finish e)) s tr t ∧ code t i = [] := by
  generalize h : budget r s i = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases more : code s i = []
    · exact ⟨[], s, .refl _, more⟩
    · obtain ⟨t, step⟩ := progressWith (finish e) ok.1 more
      have one := spend ck ok step
      obtain ⟨tr, u, path, done⟩ :=
        ih (budget r t i) (by omega) (advance (exact_ranks ck) ok step).1 rfl
      exact ⟨.tau :: tr, u, .step step path, done⟩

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

def inspect (f : File) (text : Mapping) (x : Row) : Bool :=
  let n := x.body.flatten.length
  decide (text.base ≤ x.pc ∧ x.pc + n ≤ text.base + text.len) &&
  f.function x.table x.symbol x.pc n &&
  (f.slice (text.off + (x.pc - text.base)) n).map UInt8.toBitVec == x.body.flatten &&
  LinkedGraph.accept x.pc x.body && hasJump x.extent x.graph &&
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

/-- The loaded symbol entry is ready with the entry rank as its budget. -/
theorem entry {f : File} {img : Image} {text : Mapping} {x : Row} {m}
    (tv : text.ok f) (tm : text.segment f ∈ img.segments) (loaded : Loaded img (mirror m))
    (lo : text.base ≤ x.pc) (hi : x.pc + x.body.flatten.length ≤ text.base + text.len)
    (eq : (f.slice (text.off + (x.pc - text.base)) x.body.flatten.length).map UInt8.toBitVec =
      x.body.flatten)
    (accepted : LinkedGraph.accept x.pc x.body = true) (pos : 0 < x.steps)
    (rank : x.rank (BitVec.ofNat 64 x.pc) = x.steps) (p : Platform) (s : State p) (i : CpuId) :
    let start := install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 x.pc, ms := none } x.body
    Ready x.graph x.rank start i ∧ budget x.rank start i = x.steps := by
  intro start
  refine ⟨⟨good_install s i _ accepted ?_, ?_⟩, ?_⟩
  · rw [LinkedPointer.fetch_mirror, fetch_slice tv tm loaded lo hi, eq]
  · simp only [start, cpu_install, rank]
    exact fun _ => pos
  · have ne : x.body ≠ [] := by intro h; simp [LinkedGraph.accept, h] at accepted
    simp [budget, start, ne, rank]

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
  obtain ⟨ready, cost⟩ := entry tv tm loaded lo hi eq accepted pos rank p s i
  refine ⟨cost ▸ verified ck ready, ?_⟩
  intro tr t path
  obtain ⟨_, graph, _, rfl⟩ := (simulation p i ck).sound_steps path (s₂ := start) ⟨ready, rfl⟩
  exact graph

def inspectExact (f : File) (text : Mapping) (x : Row) : Bool :=
  inspect f text x && checkExact x.extent x.graph x.rank

/-- Every completed execution from the loaded symbol entry has `x.steps` steps,
and an execution that long has completed. A faulting RET also ends it. -/
def ExactReceipt (f : File) (img : Image) (x : Row) : Prop :=
  parse f.bytes false = some img ∧ f.function x.table x.symbol x.pc x.body.flatten.length = true ∧
  ∀ prior, let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : State p) (i : CpuId),
      let start := install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 x.pc, ms := none } x.body
      let exec := LinkedGraph.machine p i x.graph true (finish x.extent)
      (∃ tr t, Steps exec start tr t ∧ code t i = []) ∧
      ∀ tr t, Steps exec start tr t → (code t i = [] ↔ tr.length = x.steps)

theorem replayExact {f : File} {img : Image} {text : Mapping} {x : Row}
    (parsed : parse f.bytes false = some img)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : inspectExact f text x = true) : ExactReceipt f img x := by
  obtain ⟨base, ck⟩ := Bool.and_eq_true_iff.mp ok
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at base
  obtain ⟨⟨⟨⟨⟨⟨⟨lo, hi⟩, sym⟩, eq⟩, accepted⟩, _⟩, _, pos, _, rank⟩, _⟩ := base
  refine ⟨parsed, sym, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, ?_⟩
  intro p s i start exec
  obtain ⟨ready, cost⟩ := entry tv tm loaded lo hi eq accepted pos rank p s i
  refine ⟨completes ck ready, fun tr t path => ?_⟩
  exact cost ▸ completed_iff ck ready path

end Solver.EndToEnd.LinkedRange
