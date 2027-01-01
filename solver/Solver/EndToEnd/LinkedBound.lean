import Solver.EndToEnd.LinkedGraph

/-! Step bound for a closed linked range. Each retirement consumes one
recorded instruction, so no execution from the entry is longer than the
partition, and a state with instructions left can always step. The bound
covers the selected processor without interference. A conditional graph has
the same bound if addresses increase or a checked rank decreases along
every edge reachable from the entry. -/
namespace Solver.EndToEnd.LinkedBlock
open Solver.Core

variable {p : Platform}

/-- A trace from a good state accounts for every recorded instruction. -/
theorem Good.steps {s t : State p} {i : CpuId} {tr : Trace} (ok : Good s i)
    (path : Steps (machine p i true) s tr t) :
    Good t i ∧ tr.length + (code t i).length = (code s i).length ∧
      (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory := by
  induction path with
  | refl => exact ⟨ok, by simp, rfl, rfl⟩
  | @step s u t l tr first _ ih =>
    have more : code s i ≠ [] := fun h => by simp [machine, h] at first
    obtain ⟨v, det, _, next, mem, ram, tail⟩ := advance ok more
    obtain ⟨_, rfl⟩ := (det l u).mp first
    obtain ⟨good, count, mem', ram'⟩ := ih next
    refine ⟨good, ?_, mem'.trans mem, ram'.trans ram⟩
    have : (code s i).length ≠ 0 := by simpa using more
    rw [tail, List.length_tail] at count
    rw [List.length_cons]
    omega

/-- Every execution from the entry retires at most `xs.length` instructions
and preserves memory. It has stopped exactly when it reaches that length. -/
def Bounded (pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId) (tr : Trace) (t : State p),
    Steps (machine p i true) (entry s i pc xs) tr t →
    tr.length ≤ xs.length ∧ t.memory = (entry s i pc xs).memory ∧
    (tr.length < xs.length → ∃ l u, (machine p i true).step t l u) ∧
    (tr.length = xs.length → ∀ l u, ¬ (machine p i true).step t l u)

theorem Closed.bounded {pc : Nat} {xs : Block} (closed : Closed pc xs) : Bounded pc xs := by
  intro p s i tr t path
  have ok : Good (entry s i pc xs) i := (closed p s i).1.initPre
  obtain ⟨good, count, _, ram⟩ := ok.steps path
  rw [show code (entry s i pc xs) i = xs from code_install ..] at count
  refine ⟨by omega, ram, fun short => ?_, fun full l u step => ?_⟩
  · have more : code t i ≠ [] := fun h => by simp [h] at count; omega
    obtain ⟨u, det, _⟩ := advance good more
    exact ⟨.tau, u, (det _ _).mpr ⟨rfl, rfl⟩⟩
  · have done : code t i = [] := List.length_eq_zero_iff.mp (by omega)
    simp [machine, done] at step

theorem Receipt.bounded {pc : Nat} {raw : List UInt8} {xs : Block}
    (receipt : Receipt pc raw xs) : Bounded pc xs :=
  receipt.2.2.1.bounded

end Solver.EndToEnd.LinkedBlock

namespace Solver.EndToEnd.LinkedGraph
open Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock

/-- Both outcomes of a conditional transfer count, independently of flags. -/
def Node.successors (next : Val) : Node → List Val
  | .scalar a => if a.terminal then [] else [next]
  | .branch _ d => [next, next + d]

/-- Every successor of the node at `pc` lies strictly above it. -/
def Node.forward (pc next : Val) (a : Node) : Bool :=
  (a.successors next).all fun dst => pc.toNat < dst.toNat

def forwardTable (g : Table) : Bool :=
  g.all fun (pc, b) => match decodeNode b with
    | none => false
    | some a => a.forward pc (pc + BitVec.ofNat 64 b.length)

theorem Node.successor {g : Table} {a : Node} {n : Nat} {c : Cpu}
    (live : c.stopped = false) (ok : a.checkAt g (c.rip + BitVec.ofNat 64 n) = true)
    (more : a.done = false) :
    (a.run n c).rip ∈ a.successors (c.rip + BitVec.ofNat 64 n) := by
  cases a with
  | scalar a =>
    simp only [checkAt, Bool.and_eq_true, Bool.not_eq_true'] at ok
    change a.terminal = false at more
    obtain ⟨rip, _⟩ := (a.frame n c live ok.1).2 more
    simp [successors, more, run, rip]
  | branch cc d =>
    simp only [checkAt, Bool.and_eq_true] at ok
    have legal : (Op.jcc cc d).lockIllegal = false := rfl
    simp only [run, X86.step, live, legal, Bool.false_eq_true, ite_false]
    split <;> simp [successors, Cpu.setRipChecked, ok.1.2]

theorem Node.ascends {g : Table} {a : Node} {n : Nat} {c : Cpu} {pc : Val}
    (live : c.stopped = false) (ok : a.checkAt g (c.rip + BitVec.ofNat 64 n) = true)
    (up : a.forward pc (c.rip + BitVec.ofNat 64 n) = true) (more : a.done = false) :
    pc.toNat < (a.run n c).rip.toNat :=
  of_decide_eq_true (List.all_eq_true.mp up _ (Node.successor live ok more))

private theorem countP_lt {α : Type} {P Q : α → Bool} {xs : List α} {x : α} (mem : x ∈ xs)
    (imp : ∀ y, Q y = true → P y = true) (hit : P x = true) (miss : Q x = false) :
    xs.countP Q < xs.countP P := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    have le : ys.countP Q ≤ ys.countP P := List.countP_mono_left fun z _ => imp z
    rcases List.mem_cons.mp mem with rfl | tail
    · simp only [List.countP_cons, hit, miss, Bool.false_eq_true, ite_true, ite_false]
      omega
    · have := ih tail
      have head := imp y
      simp only [List.countP_cons]
      cases hq : Q y <;> cases hp : P y <;> simp_all <;> omega

variable {p : Platform} {i : CpuId} {g : Table}

/-- Nodes at or above RIP, or none once the range has exited. -/
def remaining (g : Table) (s : State p) (i : CpuId) : Nat :=
  if code s i = [] then 0 else g.countP fun node => (cpu s i).rip.toNat ≤ node.1.toNat

theorem remaining_step {s t : State p} {l : Label} (ok : Good g s i)
    (up : forwardTable g = true) (step : (machine p i g true).step s l t) :
    remaining g t i < remaining g s i := by
  obtain ⟨_, ck, bytes, ready⟩ := ok
  obtain ⟨_, more, b, mem, run⟩ := step
  have hit := bytes _ _ mem
  simp only [ite_true, hit] at run
  have here := List.all_eq_true.mp ck _ mem
  have rises := List.all_eq_true.mp up _ mem
  cases h : decodeNode b with
  | none => simp [h] at here
  | some a =>
    simp only [h] at run here rises
    subst t
    have positive : 0 < g.countP fun node => (cpu s i).rip.toNat ≤ node.1.toNat :=
      List.countP_pos_iff.mpr ⟨_, mem, by simp⟩
    simp only [remaining, code_install, cpu_install, ite_eq_right more]
    cases hd : a.done
    · simp only [Bool.false_eq_true, ite_false, ite_eq_right more]
      have above := Node.ascends (ready more).1 here rises hd
      refine countP_lt mem (fun node le => ?_) (by simp) (by simpa using above)
      simp only [decide_eq_true_eq] at le ⊢
      omega
    · simpa only [ite_true] using positive

theorem Good.forward_steps {s t : State p} {tr : Trace} (ok : Good g s i)
    (up : forwardTable g = true) (path : Steps (machine p i g true) s tr t) :
    Good g t i ∧ tr.length + remaining g t i ≤ remaining g s i ∧ t.memory = s.memory := by
  induction path with
  | refl => exact ⟨ok, by simp, rfl⟩
  | step first _ ih =>
    obtain ⟨next, _, ram, _⟩ := advance ok first
    have less := remaining_step ok up first
    obtain ⟨good, count, ram'⟩ := ih next
    refine ⟨good, ?_, ram'.trans ram⟩
    rw [List.length_cons]
    omega

/-- Every execution from the entry retires at most `xs.length` instructions,
preserves memory, and can step while the range has not exited. -/
def Bounded (pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId) (tr : Trace) (t : State p),
    let g := layout (BitVec.ofNat 64 pc) xs
    Steps (machine p i g true) (entry s i pc xs) tr t →
    tr.length ≤ xs.length ∧ t.memory = (entry s i pc xs).memory ∧
    (code t i ≠ [] → ∃ l u, (machine p i g true).step t l u)

theorem layout_length (pc : Val) (xs : Block) : (layout pc xs).length = xs.length := by
  induction xs generalizing pc with
  | nil => rfl
  | cons x xs ih => simp [layout, ih]

theorem Receipt.bounded {pc : Nat} {raw : List UInt8} {xs : Block}
    (receipt : Receipt pc raw xs)
    (up : forwardTable (layout (BitVec.ofNat 64 pc) xs) = true) : Bounded pc xs := by
  intro p s i tr t g path
  have ok : Good g (entry s i pc xs) i := (receipt.2.2 p s i).1.initPre
  obtain ⟨good, count, ram⟩ := Good.forward_steps ok up path
  have start : remaining g (entry s i pc xs) i ≤ xs.length := by
    unfold remaining
    split
    · exact Nat.zero_le _
    · exact Nat.le_trans List.countP_le_length (Nat.le_of_eq (layout_length ..))
  refine ⟨by omega, ram, fun more => ?_⟩
  obtain ⟨u, step⟩ := progress good more
  exact ⟨.tau, u, step⟩

/-- Zero marks an omitted node. A positive entry and closure under both
branch outcomes prevent a certificate from omitting a reachable cycle. -/
def rankedTable (g : Table) (rank : Val → Nat) : Bool :=
  g.all fun (pc, b) => rank pc == 0 || match decodeNode b with
    | none => false
    | some a => (a.successors (pc + BitVec.ofNat 64 b.length)).all fun dst =>
        decide (0 < rank dst ∧ rank dst < rank pc)

def rankAt (g : Table) (ranks : List Nat) (pc : Val) : Nat :=
  (((g.map Prod.fst).zip ranks).lookup pc).getD 0

def checkRanks (pc : Val) (g : Table) (ranks : List Nat) : Bool :=
  let rank := rankAt g ranks
  decide (0 < rank pc ∧ rank pc ≤ g.length) && rankedTable g rank

theorem Good.ranked_steps {s t : State p} {tr : Trace} {rank : Val → Nat}
    (ok : Good g s i) (checked : rankedTable g rank = true)
    (pos : 0 < rank (cpu s i).rip) (path : Steps (machine p i g true) s tr t) :
    Good g t i ∧ tr.length ≤ rank (cpu s i).rip ∧ t.memory = s.memory := by
  induction path with
  | refl => exact ⟨ok, Nat.zero_le _, rfl⟩
  | @step s u t l tr first tail ih =>
    obtain ⟨next, _, ram, _, more, b, mem, run⟩ := advance ok first
    have here := List.all_eq_true.mp ok.2.1 _ mem
    have edges := List.all_eq_true.mp checked _ mem
    simp only [Bool.false_eq_true, ite_false] at run
    cases h : decodeNode b with
    | none => simp [h] at here
    | some a =>
      simp only [h] at here run
      subst u
      rw [List.length_cons]
      cases hd : a.done with
      | true =>
        cases tail with
        | refl => exact ⟨next, pos, ram⟩
        | step later _ => exact False.elim (later.2.1 (by simp [hd]))
      | false =>
        simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos), Bool.false_or, h] at edges
        have succ := Node.successor (ok.2.2.2 more).1 here hd
        have drop := of_decide_eq_true (List.all_eq_true.mp edges _ succ)
        obtain ⟨good, len, same⟩ := ih next (by rw [cpu_install]; exact drop.1)
        rw [cpu_install] at len
        exact ⟨good, Nat.lt_of_le_of_lt len drop.2, same.trans ram⟩

theorem Receipt.ranked {pc : Nat} {raw : List UInt8} {xs : Block}
    (receipt : Receipt pc raw xs) (ranks : List Nat)
    (checked : checkRanks (BitVec.ofNat 64 pc) (layout (BitVec.ofNat 64 pc) xs) ranks = true) :
    Bounded pc xs := by
  intro p s i tr t g path
  have ok : Good g (entry s i pc xs) i := (receipt.2.2 p s i).1.initPre
  simp only [checkRanks, Bool.and_eq_true, decide_eq_true_eq, layout_length] at checked
  have start : (cpu (entry s i pc xs) i).rip = BitVec.ofNat 64 pc := by
    simp only [entry, cpu_install]
  obtain ⟨good, len, ram⟩ := ok.ranked_steps checked.2 (by rw [start]; exact checked.1.1) path
  rw [start] at len
  refine ⟨Nat.le_trans len checked.1.2, ram, fun more => ?_⟩
  obtain ⟨u, step⟩ := progress good more
  exact ⟨.tau, u, step⟩

end Solver.EndToEnd.LinkedGraph
