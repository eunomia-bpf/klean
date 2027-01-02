import Solver.Certificate.LinkedPointer

/-! Bounds through internal direct jumps, on the original executable store. -/
namespace Solver.EndToEnd.LinkedRange
open Solver.Binary.LinkedCfg Solver.Core Solver.Binary.Artifact Solver.Machine.Image X86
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
  (decoded g).all fun (pc, next, op) => op.any fun a =>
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
  have ranks := List.all_eq_true.mp ck _ (List.mem_map_of_mem mem)
  simp only [dec, Option.any_some, beq_iff_eq, Bool.or_eq_true] at ranks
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

theorem rule (p : Platform) (i : CpuId) (ck : checkRanks e g r = true) :
    Rule (LinkedGraph.machine p i g true (finish e)) (LinkedGraph.machine p i g false (finish e))
      (fun s => Ready g r s i) (LinkedBlock.frame i) := by
  intro s l t ok step
  obtain ⟨next, _, mem, ram, lifted⟩ := advance ck ok step
  exact ⟨next, ⟨mem, ram⟩, lifted⟩

def simulation (p : Platform) (i : CpuId) (ck : checkRanks e g r = true) :=
  (rule p i ck).simulation

def contract (p : Platform) (i : CpuId) (e : Extent) (g : Table) (r : Rank) (n : Nat) :
    Contract (platform p) where
  pre s := Ready g r s i ∧ budget r s i = n
  post s := Ready g r s i ∧ (code s i ≠ [] →
    ∃ t, (LinkedGraph.machine p i g true (finish e)).step s .tau t)
  rely _ _ := True
  guarantee := LinkedBlock.frame i
  traceSafe tr := tr.length ≤ n

theorem verified {s : State p} (ck : checkRanks e g r = true) (ok : Ready g r s i) :
    ContractSatisfied (LinkedGraph.machine p i g true (finish e)) s
      (contract p i e g r (budget r s i)) := by
  refine (rule p i ck).verified ok ⟨ok, rfl⟩ (fun _ h => ⟨h, progressWith _ h.1⟩) ?_
  intro tr t path
  exact Nat.le_of_add_right_le ((rule p i ck).ranked (fun u => budget r u i)
    (fun _ _ _ h step => (advance ck h step).2.1) ok path)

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
  (decoded g).any fun (_, next, op) => op.any fun a => (internal e next a).isSome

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
    refine ⟨good_install s i _ accepted ?_, ?_⟩
    · rw [LinkedPointer.fetch_mirror, fetch_slice tv tm loaded lo hi, eq]
    · simp only [start, cpu_install, rank]
      exact fun _ => pos
  have cost : budget x.rank start i = x.steps := by
    have ne : x.body ≠ [] := by intro h; simp [LinkedGraph.accept, h] at accepted
    simp [budget, start, ne, rank]
  exact ⟨cost ▸ verified ck ready, fun _ _ path => ((rule p i ck).replay ready path).1⟩

end Solver.EndToEnd.LinkedRange

/-! A taken back edge and its scalar header share the checked table and
the original store. The header falls through and leaves the CPU live. -/
namespace Solver.EndToEnd.LinkedBackedge
open Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock
open Solver.EndToEnd.LinkedGraph

variable {p : Platform} {i : CpuId} {g : Table}

theorem backedge_header {s t u : State p} {l : Label}
    (ok : Good g s i)
    (step : (machine p i g true).step s l t)
    (back : (cpu t i).rip.toNat < (cpu s i).rip.toNat)
    (headerScalar : ∀ b a, ((cpu t i).rip, b) ∈ g → decodeNode b = some a →
      ∃ a', a = .scalar a' ∧ a'.terminal = false)
    (headerStep : (machine p i g true).step t .tau u) :
    (cpu u i).mem = (cpu s i).mem ∧ u.memory = s.memory ∧
    (cpu t i).rip.toNat < (cpu s i).rip.toNat ∧
    ∃ b a', ((cpu t i).rip, b) ∈ g ∧ decodeNode b = some (.scalar a') ∧
      a'.terminal = false ∧
      (cpu u i).rip = (cpu t i).rip + BitVec.ofNat 64 b.length ∧
      (cpu u i).stopped = false := by
  obtain ⟨goodT, memT, ramT, _⟩ := advance ok step
  obtain ⟨_, more, b, a, mem, dec, check, rfl⟩ := checked_step goodT headerStep
  obtain ⟨a', rfl, hterm⟩ := headerScalar b a mem dec
  have live : (cpu t i).stopped = false := (goodT.2.2.2 more).1
  have legal : a'.op.lockIllegal = false := by
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp check).2
  obtain ⟨same, next⟩ := Action.frame a' b.length (cpu t i) live legal
  refine ⟨?_, ?_, back, b, a', mem, dec, hterm, ?_⟩
  · simpa only [cpu_install, Node.run] using same.trans memT
  · exact (congrArg mirror same).trans (goodT.1.symm.trans ramT)
  · simpa only [cpu_install, Node.run] using next hterm

/-- The header step exists whenever the invocation has not ended. -/
theorem backedge_header_step {s t : State p}
    (ok : Good g s i)
    (step : (machine p i g true).step s l t)
    (back : (cpu t i).rip.toNat < (cpu s i).rip.toNat)
    (more : code t i ≠ [])
    (headerScalar : ∀ b a, ((cpu t i).rip, b) ∈ g → decodeNode b = some a →
      ∃ a', a = .scalar a' ∧ a'.terminal = false) :
    ∃ u, (machine p i g true).step t .tau u ∧
      (cpu u i).mem = (cpu s i).mem ∧ u.memory = s.memory ∧
      (cpu t i).rip.toNat < (cpu s i).rip.toNat ∧
      ∃ b a', ((cpu t i).rip, b) ∈ g ∧ decodeNode b = some (.scalar a') ∧
        a'.terminal = false ∧
        (cpu u i).rip = (cpu t i).rip + BitVec.ofNat 64 b.length ∧
        (cpu u i).stopped = false := by
  obtain ⟨goodT, _, _, _⟩ := advance ok step
  obtain ⟨u, headerStep⟩ := progress goodT more
  exact ⟨u, headerStep, backedge_header ok step back headerScalar headerStep⟩

end Solver.EndToEnd.LinkedBackedge
