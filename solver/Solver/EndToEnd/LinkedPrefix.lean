import Solver.EndToEnd.LinkedWrites

/-! Shared prefix machinery for linked-range checkers. The selected-processor
semantics, graph ordering, replay prefix, and machine/graph path conversion
are independent of any particular bound, so bound checkers compose them
instead of restating them. Nothing here claims execution after the first
transfer or under interference. -/
namespace Solver.EndToEnd.LinkedWrites
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 X86

/-- Retirements of one processor, with fetches taken from the shared text. -/
def selected (p : Platform) (select : Select) (i : CpuId) : MachineSemantics (platform p) where
  step s l t := ∃ op,
    let c := s.cpus i
    let a : State := c.arch
    select s.memory a.isa.rip.toNat op ∧ ready op a ∧
    l = (effect op i a).1 ∧ t = replaceCpu s i { c with arch := (effect op i a).2 }

theorem selected_step {p : Platform} {select : Select} {i : CpuId}
    {s t : MachineState (platform p)} {l : Label} (h : (selected p select i).step s l t) :
    (machine p select).step s l t :=
  ⟨i, h⟩

/-- Node addresses increase, so an address names at most one instruction. -/
def ascending : Graph → Bool
  | x :: y :: rest => decide (x.1 < y.1) && ascending (y :: rest)
  | _ => true

theorem ascending_above {x : Nat × Insn} {g : Graph} (ok : ascending (x :: g) = true) :
    ∀ y ∈ g, x.1 < y.1 := by
  induction g generalizing x with
  | nil => simp
  | cons z g ih =>
    simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro y mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ok.1
    · exact Nat.lt_trans ok.1 (ih ok.2 y tail)

theorem ascending_unique {g : Graph} (ok : ascending g = true) {pc : Nat} {a b : Insn}
    (left : (pc, a) ∈ g) (right : (pc, b) ∈ g) : a = b := by
  induction g with
  | nil => simp at left
  | cons x g ih =>
    have above := ascending_above ok
    have tail : ascending g = true := by
      cases g with
      | nil => rfl
      | cons y g =>
        simp only [ascending, Bool.and_eq_true] at ok
        exact ok.2
    rcases List.mem_cons.mp left with l | l <;> rcases List.mem_cons.mp right with r | r
    · exact (Prod.mk.inj (l.trans r.symm)).2
    · have := above _ r
      rw [← l] at this
      exact absurd this (Nat.lt_irrefl _)
    · have := above _ l
      rw [← r] at this
      exact absurd this (Nat.lt_irrefl _)
    · exact ih tail l r

def after : Plan → State → State
  | [], a => a
  | (x, n) :: xs, a => after xs (retire a (x.run n a.isa))

/-- The first `k` recorded instructions determine every `k`-step execution. -/
def Forced (g : Graph) (i : CpuId) (xs : Plan) (a : State) (k : Nat) : Prop :=
  let b := after (xs.take k) a
  Path g i a (List.replicate k .tau) b ∧
  (∀ tr c, Path g i a tr c → tr.length = k → tr = List.replicate k .tau ∧ c = b) ∧
  (∀ q, q ∉ footprint (xs.take k) a.isa → b.isa.mem.read q = a.isa.mem.read q) ∧
  (k < xs.length → b.isa.stopped = false ∧
    (graph a.isa.rip xs)[k]?.map Prod.fst = some b.isa.rip.toNat)

theorem forced {xs : Plan} {g : Graph} (ok : checkPlan xs = true) (order : ascending g = true)
    (i : CpuId) (a : State) (live : xs ≠ [] → a.isa.stopped = false)
    (sub : ∀ x ∈ graph a.isa.rip xs, x ∈ g) (k : Nat) (le : k ≤ xs.length) :
    Forced g i xs a k := by
  induction xs generalizing a k with
  | nil =>
    obtain rfl : k = 0 := Nat.le_zero.mp le
    refine ⟨.done _, fun tr c path len => ?_, fun _ _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
    obtain rfl := List.length_eq_zero_iff.mp len
    cases path
    exact ⟨rfl, rfl⟩
  | cons head xs ih =>
    obtain ⟨x, n⟩ := head
    simp only [checkPlan, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
    obtain ⟨⟨⟨valid, legal⟩, last⟩, tail⟩ := ok
    have alive := live (by simp)
    have here : (graph a.isa.rip ((x, n) :: xs))[0]?.map Prod.fst = some a.isa.rip.toNat := by
      simp [graph, instructions, chain]
    cases k with
    | zero =>
      refine ⟨.done _, fun tr c path len => ?_, fun _ _ => rfl, fun _ => ⟨alive, here⟩⟩
      obtain rfl := List.length_eq_zero_iff.mp len
      cases path
      exact ⟨rfl, rfl⟩
    | succ k =>
      obtain ⟨frame, next⟩ := x.frame n _ alive valid legal
      have more (ne : xs ≠ []) := next (last.trans (List.isEmpty_eq_false_iff.mpr ne))
      let b := retire a (x.run n a.isa)
      simp only [graph, instructions, List.map_cons, chain] at sub
      have hit := sub _ (List.mem_cons_self ..)
      have suffix : ∀ y ∈ graph b.isa.rip xs, y ∈ g := by
        intro y mem
        by_cases e : xs = []
        · simp [e, graph, instructions, chain] at mem
        change y ∈ graph (x.run n a.isa).rip xs at mem
        rw [(more e).1] at mem
        exact sub y (List.mem_cons_of_mem _ mem)
      obtain ⟨path, only, outside, boundary⟩ :=
        ih tail b (fun ne => (more ne).2) suffix k (Nat.le_of_succ_le_succ le)
      refine ⟨?_, fun tr c run len => ?_, fun q miss => ?_, fun short => ?_⟩
      · exact .next (op := .user ⟨x.op, n⟩) hit ⟨alive, by simp⟩ rfl path
      · cases run with
        | done => simp at len
        | next found _ eq rest =>
          obtain rfl := ascending_unique order found hit
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
          obtain ⟨rfl, rfl⟩ := only _ _ rest (Nat.succ.inj len)
          exact ⟨rfl, rfl⟩
      · simp only [List.take_succ_cons, footprint, List.mem_append, not_or] at miss
        exact (outside q miss.2).trans (frame.2 q miss.1)
      · have inner : k < xs.length := Nat.lt_of_succ_lt_succ short
        have ne : xs ≠ [] := by intro h; simp [h] at inner
        obtain ⟨stopped, at_k⟩ := boundary inner
        refine ⟨stopped, ?_⟩
        have rip : b.isa.rip = a.isa.rip + BitVec.ofNat 64 n := (more ne).1
        rw [rip] at at_k
        show Option.map Prod.fst
          ((chain (a.isa.rip + BitVec.ofNat 64 n) (instructions xs))[k]?) = _
        exact at_k

private theorem replace_twice {p : Platform} (s : MachineState (platform p)) (i : CpuId)
    (c d : CpuState (platform p)) : replaceCpu (replaceCpu s i c) i d = replaceCpu s i d := by
  simp only [replaceCpu]
  congr
  funext j
  by_cases h : j = i <;> simp [h]

/-- Selected executions of the shared-text machine are graph paths. -/
theorem selected_path {p : Platform} {code : List Slice} {g : Graph} (ok : lift code = some g)
    {i : CpuId} {s t : MachineState (platform p)} {tr : Trace}
    (run : Steps (selected p (fromBytes code) i) s tr t) (bound : Bound code s.memory) :
    Path g i (s.cpus i).arch tr (t.cpus i).arch ∧
      t = replaceCpu s i { s.cpus i with arch := (t.cpus i).arch } := by
  induction run with
  | refl s => exact ⟨.done _, (replaceCpu_self s i).symm⟩
  | @step s u t l tr first _ ih =>
    have graphStep := (step_iff ok bound).mp (selected_step first)
    have memory := text_preserved graphStep
    obtain ⟨op, select, live, label, next⟩ := first
    have member : ((s.cpus i).arch.isa.rip.toNat, op) ∈ g := by
      obtain ⟨x, hx, pc, dec⟩ := select
      exact (lift_exact ok _ _).mpr ⟨x, hx, pc, by simpa [bound x hx] using dec⟩
    obtain ⟨path, last⟩ := ih (memory ▸ bound)
    refine ⟨.next member live (Prod.ext label.symm ?_) path, ?_⟩
    · rw [next]
      simp [replaceCpu]
    · refine last.trans ?_
      rw [next]
      simp only [replaceCpu, ↓reduceIte]
      congr
      funext j
      by_cases h : j = i <;> simp [h]

theorem path_selected {p : Platform} {code : List Slice} {g : Graph} (ok : lift code = some g)
    {i : CpuId} {a z : State} {tr : Trace} (path : Path g i a tr z)
    (s : MachineState (platform p)) (bound : Bound code s.memory) (start : (s.cpus i).arch = a) :
    Steps (selected p (fromBytes code) i) s tr (replaceCpu s i { s.cpus i with arch := z }) := by
  induction path generalizing s with
  | done =>
    rw [← start]
    exact (replaceCpu_self s i).symm ▸ .refl s
  | @next a b z l tr op atPC live eq _ ih =>
    let u := replaceCpu s i { s.cpus i with arch := b }
    have one : (selected p (fromBytes code) i).step s l u := by
      obtain ⟨x, hx, pc, dec⟩ := (lift_exact ok _ _).mp atPC
      refine ⟨op, ⟨x, hx, ?_, by rw [bound x hx]; exact dec⟩, ?_⟩
      · rw [pc, start]
      · simp [start, eq, u, live]
    have tail := ih u bound (by simp [u, replaceCpu]; rfl)
    have same : replaceCpu u i { u.cpus i with arch := z } =
        replaceCpu s i { s.cpus i with arch := z } := by
      have control : u.cpus i = { s.cpus i with arch := b } := by simp [u, replaceCpu]
      rw [control]
      exact replace_twice ..
    exact .step one (same ▸ tail)

end Solver.EndToEnd.LinkedWrites
