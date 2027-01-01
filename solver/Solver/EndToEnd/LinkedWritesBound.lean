import Solver.EndToEnd.LinkedWrites

/-! Execution to the first transfer of a linked range with data stores. For
the selected processor, every execution of at most the recorded number of
instructions is determined by the entry state. Nothing is claimed about
execution after the first transfer or under interference. -/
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

/-- The replayed graph keeps the recorded boundaries in increasing order. -/
def boundaries (r : Row) : Bool :=
  (lift (layout r.pc r.body)).any fun g =>
    ascending g && g.map Prod.fst == (layout r.pc r.body).map Slice.pc

/-- From a live entry, each `k` up to the recorded instruction count has one
`k`-step execution of the selected processor. -/
def Bounded (img : Image) (r : Row) : Prop :=
  let code := layout r.pc r.body
  ∃ xs : Plan, checkPlan xs = true ∧ widths xs = r.stores ∧ widths xs ≠ [] ∧
    lift code = some (graph (BitVec.ofNat 64 r.pc) xs) ∧ xs.length = code.length ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before →
      ContractSatisfied (machine p (fromBytes code)) s (contract p (graph (BitVec.ofNat 64 r.pc) xs)) ∧
      ∀ i, let a : State := (s.cpus i).arch
        a.isa.rip = BitVec.ofNat 64 r.pc → a.isa.stopped = false →
        ∀ k, k ≤ code.length →
          let b := after (xs.take k) a
          (∀ tr t, tr.length = k →
            (Steps (selected p (fromBytes code) i) s tr t ↔
              tr = List.replicate k .tau ∧ t = replaceCpu s i { s.cpus i with arch := b })) ∧
          (∀ q, q ∉ footprint (xs.take k) a.isa → b.isa.mem.read q = a.isa.mem.read q) ∧
          (k < code.length → b.isa.stopped = false ∧
            (code.map Slice.pc)[k]? = some b.isa.rip.toNat)

theorem boundedBody {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspectBody f text r = true)
    (order : boundaries r = true) : Bounded img r := by
  simp only [inspectBody, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.any_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨extent, bytes⟩, xs, _, ⟨⟨⟨ck, writes⟩, eq⟩, lifted⟩⟩ := ok
  simp only [boundaries, lifted, Option.any_some, Bool.and_eq_true, beq_iff_eq] at order
  obtain ⟨sorted, addresses⟩ := order
  have count : xs.length = (layout r.pc r.body).length := by
    simpa [graph, instructions, chain_length] using congrArg List.length addresses
  refine ⟨xs, ck, eq, writes, lifted, count, ?_⟩
  intro before p s loaded
  have bound : Bound (layout r.pc r.body) s.memory := by
    rw [loaded]
    obtain ⟨_, same, bound⟩ := installed (xs := r.body) parsed valid mem extent bytes rfl
    cases Option.some.inj (same.symm.trans parsed)
    exact bound before
  refine ⟨verified ck lifted p s bound, ?_⟩
  intro i a rip live k le
  obtain ⟨path, only, outside, boundary⟩ :=
    forced (g := graph (BitVec.ofNat 64 r.pc) xs) ck sorted i a (fun _ => live)
      (by rw [show a.isa.rip = _ from rip]; exact fun _ h => h) k (count ▸ le)
  refine ⟨fun tr t len => ⟨fun run => ?_, ?_⟩, outside, fun short => ?_⟩
  · obtain ⟨walk, last⟩ := selected_path lifted run bound
    obtain ⟨trace, state⟩ := only _ _ walk len
    exact ⟨trace, state ▸ last⟩
  · rintro ⟨rfl, rfl⟩
    exact path_selected lifted path s bound rfl
  · obtain ⟨running, address⟩ := boundary (count ▸ short)
    rw [show a.isa.rip = _ from rip, ← List.getElem?_map, addresses] at address
    exact ⟨running, address⟩
where
  chain_length (pc : Val) (ops : List Insn) : (chain pc ops).length = ops.length := by
    induction ops generalizing pc with
    | nil => rfl
    | cons op ops ih => simp [chain, ih]

theorem bounded {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspect f text r = true)
    (order : boundaries r = true) : Bounded img r :=
  boundedBody parsed valid mem (Bool.and_eq_true_iff.mp ok).2 order

/-- As `Bounded`, but the plan writes nothing: every `widths` entry is
absent, so no instruction stores to memory or pushes to the stack. -/
def BoundedReadOnly (img : Image) (r : Row) : Prop :=
  let code := layout r.pc r.body
  ∃ xs : Plan, checkPlan xs = true ∧ widths xs = r.stores ∧ widths xs = [] ∧
    lift code = some (graph (BitVec.ofNat 64 r.pc) xs) ∧ xs.length = code.length ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before →
      ContractSatisfied (machine p (fromBytes code)) s (contract p (graph (BitVec.ofNat 64 r.pc) xs)) ∧
      ∀ i, let a : State := (s.cpus i).arch
        a.isa.rip = BitVec.ofNat 64 r.pc → a.isa.stopped = false →
        ∀ k, k ≤ code.length →
          let b := after (xs.take k) a
          (∀ tr t, tr.length = k →
            (Steps (selected p (fromBytes code) i) s tr t ↔
              tr = List.replicate k .tau ∧ t = replaceCpu s i { s.cpus i with arch := b })) ∧
          (∀ q, q ∉ footprint (xs.take k) a.isa → b.isa.mem.read q = a.isa.mem.read q) ∧
          (k < code.length → b.isa.stopped = false ∧
            (code.map Slice.pc)[k]? = some b.isa.rip.toNat)

theorem boundedReadOnlyBody {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspectReadOnlyBody f text r = true)
    (order : boundaries r = true) : BoundedReadOnly img r := by
  simp only [inspectReadOnlyBody, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.any_eq_true] at ok
  obtain ⟨⟨extent, bytes⟩, xs, _, ⟨⟨⟨ck, empty⟩, eq⟩, lifted⟩⟩ := ok
  have empty' : widths xs = [] := by
    cases h : widths xs with
    | nil => rfl
    | cons _ _ => simp [h] at empty
  simp only [boundaries, lifted, Option.any_some, Bool.and_eq_true, beq_iff_eq] at order
  obtain ⟨sorted, addresses⟩ := order
  have chain_length (pc : Val) (ops : List Insn) : (chain pc ops).length = ops.length := by
    induction ops generalizing pc with
    | nil => rfl
    | cons op ops ih => simp [chain, ih]
  have count : xs.length = (layout r.pc r.body).length := by
    simpa [graph, instructions, chain_length] using congrArg List.length addresses
  refine ⟨xs, ck, eq, empty', lifted, count, ?_⟩
  intro before p s loaded
  have bound : Bound (layout r.pc r.body) s.memory := by
    rw [loaded]
    obtain ⟨_, same, bound⟩ := installed (xs := r.body) parsed valid mem extent bytes rfl
    cases Option.some.inj (same.symm.trans parsed)
    exact bound before
  refine ⟨verified ck lifted p s bound, ?_⟩
  intro i a rip live k le
  obtain ⟨path, only, outside, boundary⟩ :=
    forced (g := graph (BitVec.ofNat 64 r.pc) xs) ck sorted i a (fun _ => live)
      (by rw [show a.isa.rip = _ from rip]; exact fun _ h => h) k (count ▸ le)
  refine ⟨fun tr t len => ⟨fun run => ?_, ?_⟩, outside, fun short => ?_⟩
  · obtain ⟨walk, last⟩ := selected_path lifted run bound
    obtain ⟨trace, state⟩ := only _ _ walk len
    exact ⟨trace, state ▸ last⟩
  · rintro ⟨rfl, rfl⟩
    exact path_selected lifted path s bound rfl
  · obtain ⟨running, address⟩ := boundary (count ▸ short)
    rw [show a.isa.rip = _ from rip, ← List.getElem?_map, addresses] at address
    exact ⟨running, address⟩

/-- The symbol begins at entry. The plan begins at the saved return PC. -/
structure Continuation where
  entry : Nat
  site : Nat
  callBytes : List UInt8
  body : Row

namespace Continuation

def displacement (bs : List UInt8) : Option Val := do
  let .call d ← Solver.Certificate.LinkedFlow.decode bs | none
  return d

def check (f : File) (text : Mapping) (c : Continuation) : Bool :=
  let r := c.body
  let n := c.callBytes.length
  f.function r.table r.symbol c.entry r.extent &&
    decide (c.entry ≤ c.site ∧ c.site + n = r.pc ∧ r.pc + r.body.flatten.length ≤ c.entry + r.extent) &&
    decide (text.base ≤ c.site ∧ c.site + n ≤ text.base + text.len ∧
      r.pc < 2^64 ∧ r.pc + r.body.flatten.length ≤ 2^64) &&
    f.slice (text.off + (c.site - text.base)) n == c.callBytes &&
    ((displacement c.callBytes).any fun d =>
      canonical (BitVec.ofNat 64 r.pc) && canonical (BitVec.ofNat 64 r.pc + d)) &&
    inspectBody f text r && boundaries r

/-- CALL saves exactly the PC at which the bounded execution starts.
The two executions need not have the same data store or registers. -/
def Receipt (f : File) (img : Image) (c : Continuation) : Prop :=
  let r := c.body
  let pc := BitVec.ofNat 64 r.pc
  parse f.bytes false = some img ∧ f.function r.table r.symbol c.entry r.extent = true ∧
  (c.entry ≤ c.site ∧ c.site + c.callBytes.length = r.pc ∧
    r.pc + r.body.flatten.length ≤ c.entry + r.extent) ∧
  r.pc < 2^64 ∧ Bounded img r ∧ canonical pc = true ∧
  ∃ d, decode c.callBytes = some (.user ⟨.call (.rel d), c.callBytes.length⟩) ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before → ∀ i, let a : State := (s.cpus i).arch
        a.isa.rip.toNat = c.site → a.isa.stopped = false →
        ∃ t, (selected p (fromBytes [⟨c.site, c.callBytes⟩]) i).step s .tau t ∧
          (t.cpus i).arch.isa.rip = pc + d ∧ (t.cpus i).arch.isa.stopped = false ∧
          Solver.Certificate.LinkedFlow.saved (t.cpus i).arch.isa = pc

def checkReadOnly (f : File) (text : Mapping) (c : Continuation) : Bool :=
  let r := c.body
  let n := c.callBytes.length
  f.function r.table r.symbol c.entry r.extent &&
    decide (c.entry ≤ c.site ∧ c.site + n = r.pc ∧ r.pc + r.body.flatten.length ≤ c.entry + r.extent) &&
    decide (text.base ≤ c.site ∧ c.site + n ≤ text.base + text.len ∧
      r.pc < 2^64 ∧ r.pc + r.body.flatten.length ≤ 2^64) &&
    f.slice (text.off + (c.site - text.base)) n == c.callBytes &&
    ((displacement c.callBytes).any fun d =>
      canonical (BitVec.ofNat 64 r.pc) && canonical (BitVec.ofNat 64 r.pc + d)) &&
    inspectReadOnlyBody f text r && boundaries r

/-- As `Receipt`, but the continuation plan writes nothing: no data stores
and no PUSH, so every byte outside the (empty) footprint keeps its value. -/
def ReceiptReadOnly (f : File) (img : Image) (c : Continuation) : Prop :=
  let r := c.body
  let pc := BitVec.ofNat 64 r.pc
  parse f.bytes false = some img ∧ f.function r.table r.symbol c.entry r.extent = true ∧
  (c.entry ≤ c.site ∧ c.site + c.callBytes.length = r.pc ∧
    r.pc + r.body.flatten.length ≤ c.entry + r.extent) ∧
  r.pc < 2^64 ∧ BoundedReadOnly img r ∧ canonical pc = true ∧
  ∃ d, decode c.callBytes = some (.user ⟨.call (.rel d), c.callBytes.length⟩) ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before → ∀ i, let a : State := (s.cpus i).arch
        a.isa.rip.toNat = c.site → a.isa.stopped = false →
        ∃ t, (selected p (fromBytes [⟨c.site, c.callBytes⟩]) i).step s .tau t ∧
          (t.cpus i).arch.isa.rip = pc + d ∧ (t.cpus i).arch.isa.stopped = false ∧
          Solver.Certificate.LinkedFlow.saved (t.cpus i).arch.isa = pc

/-- Shared proof that the CALL step saves the continuation PC. -/
private theorem callStep {f : File} {img : Image} {text : Mapping} {c : Continuation}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments)
    (_sym : f.function c.body.table c.body.symbol c.entry c.body.extent = true)
    (extent : c.entry ≤ c.site ∧ c.site + c.callBytes.length = c.body.pc ∧
      c.body.pc + c.body.body.flatten.length ≤ c.entry + c.body.extent)
    (lo : text.base ≤ c.site ∧ c.site + c.callBytes.length ≤ text.base + text.len ∧
      c.body.pc < 2^64 ∧ c.body.pc + c.body.body.flatten.length ≤ 2^64)
    (bytes : f.slice (text.off + (c.site - text.base)) c.callBytes.length = c.callBytes)
    (d : Val) (disp : Solver.Certificate.LinkedFlow.decode c.callBytes = some (.call d))
    (target : canonical (BitVec.ofNat 64 c.body.pc + d) = true) :
    ∃ d', decode c.callBytes = some (.user ⟨.call (.rel d'), c.callBytes.length⟩) ∧
      ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
        s.memory = load img before → ∀ i, let a : State := (s.cpus i).arch
          a.isa.rip.toNat = c.site → a.isa.stopped = false →
          ∃ t, (selected p (fromBytes [⟨c.site, c.callBytes⟩]) i).step s .tau t ∧
            (t.cpus i).arch.isa.rip = BitVec.ofNat 64 c.body.pc + d' ∧
            (t.cpus i).arch.isa.stopped = false ∧
            Solver.Certificate.LinkedFlow.saved (t.cpus i).arch.isa = BitVec.ofNat 64 c.body.pc := by
  have dec := (decodeAs_exact disp).1
  refine ⟨d, dec, ?_⟩
  intro before p s loaded i a rip live
  have fetchEq : fetch s.memory c.site c.callBytes.length = c.callBytes := by
    rw [loaded, fetch_slice valid mem (load_loaded (parse_check parsed) before) lo.1 lo.2.1, bytes]
  let op : Insn := .user ⟨.call (.rel d), c.callBytes.length⟩
  let b := (effect op i a).2
  refine ⟨replaceCpu s i { s.cpus i with arch := b },
    ⟨op, ⟨⟨c.site, c.callBytes⟩, List.mem_cons_self .., rip.symm, ?_⟩,
      ⟨live, by simp [op]⟩, rfl, rfl⟩, ?_⟩
  · rw [fetchEq]
    exact dec
  · have next : a.isa.rip + BitVec.ofNat 64 c.callBytes.length = BitVec.ofNat 64 c.body.pc := by
      rw [← extent.2.1, ← rip, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [replaceCpu, ↓reduceIte]
    change b.isa.rip = _ ∧ b.isa.stopped = false ∧ Solver.Certificate.LinkedFlow.saved b.isa = _
    simp only [b, effect, op, retire, X86.step, live, next, target, ↓reduceIte]
    refine ⟨rfl, live, ?_⟩
    simp [Solver.Certificate.LinkedFlow.saved, Cpu.push, Cpu.setRip, Cpu.readMem, Cpu.writeMem,
      Cpu.setReg, Value.writeView, Solver.Machine.Arch.X86.readBack]

theorem replay {f : File} {img : Image} {text : Mapping} {c : Continuation}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : check f text c = true) :
    Receipt f img c := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨sym, extent⟩, ⟨lo, hi, fits, ub⟩⟩, bytes⟩, d, disp, canon, target⟩, body⟩, order⟩ := ok
  have call : Solver.Certificate.LinkedFlow.decode c.callBytes = some (.call d) := by
    unfold displacement at disp
    cases h : Solver.Certificate.LinkedFlow.decode c.callBytes with
    | none => simp [h] at disp
    | some op => cases op <;> simp [h] at disp <;> rw [disp]
  obtain ⟨d', dec', step⟩ := callStep parsed valid mem sym extent ⟨lo, hi, fits, ub⟩ bytes d call target
  exact ⟨parsed, sym, extent, fits, boundedBody parsed valid mem body order, canon, d', dec', step⟩

theorem replayReadOnly {f : File} {img : Image} {text : Mapping} {c : Continuation}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : checkReadOnly f text c = true) :
    ReceiptReadOnly f img c := by
  simp only [checkReadOnly, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨sym, extent⟩, ⟨lo, hi, fits, ub⟩⟩, bytes⟩, d, disp, canon, target⟩, body⟩, order⟩ := ok
  have call : Solver.Certificate.LinkedFlow.decode c.callBytes = some (.call d) := by
    unfold displacement at disp
    cases h : Solver.Certificate.LinkedFlow.decode c.callBytes with
    | none => simp [h] at disp
    | some op => cases op <;> simp [h] at disp <;> rw [disp]
  obtain ⟨d', dec', step⟩ := callStep parsed valid mem sym extent ⟨lo, hi, fits, ub⟩ bytes d call target
  exact ⟨parsed, sym, extent, fits, boundedReadOnlyBody parsed valid mem body order, canon, d', dec', step⟩

end Continuation
end Solver.EndToEnd.LinkedWrites
