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
    have tail : ascending g = true := by cases g <;> simp_all [ascending]
    simp only [List.mem_cons] at left right
    grind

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
  obtain ⟨path, outside, boundary⟩ := prefix_run ok i a live sub k le
  refine ⟨path, fun tr c run len => ?_, outside, boundary⟩
  exact path_unique order run path (by simpa using len)
where
  path_unique {g : Graph} (sorted : ascending g = true) {a b c : State} {tr tr' : Trace}
      (left : Path g i a tr b) (right : Path g i a tr' c) (len : tr.length = tr'.length) :
      tr = tr' ∧ b = c := by
    induction left generalizing c tr' with
    | done => cases right <;> simp_all
    | next hit _ eq _ ih =>
      cases right with
      | done => simp at len
      | next found _ eq' rest =>
        obtain rfl := ascending_unique sorted hit found
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq.symm.trans eq')
        obtain ⟨rfl, rfl⟩ := ih rest (Nat.succ.inj len)
        exact ⟨rfl, rfl⟩

variable {p : Platform} {code : List Slice} {g : Graph}

private theorem replace_arch (s : MachineState (platform p)) (i : CpuId) (a b : State) :
    let u := replaceCpu s i { s.cpus i with arch := a }
    replaceCpu u i { u.cpus i with arch := b } = replaceCpu s i { s.cpus i with arch := b } := by
  simp only [replaceCpu, ↓reduceIte]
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
    obtain ⟨op, ⟨x, hx, pc, dec⟩, live, rfl, rfl⟩ := first
    obtain ⟨path, last⟩ := ih bound
    have hit := (lift_exact ok _ op).mpr ⟨x, hx, pc, by simpa [bound x hx] using dec⟩
    simp only [replaceCpu, ↓reduceIte] at path
    exact ⟨.next hit live rfl path, last.trans (replace_arch ..)⟩

theorem path_selected {p : Platform} {code : List Slice} {g : Graph} (ok : lift code = some g)
    {i : CpuId} {a z : State} {tr : Trace} (path : Path g i a tr z)
    (s : MachineState (platform p)) (bound : Bound code s.memory) (start : (s.cpus i).arch = a) :
    Steps (selected p (fromBytes code) i) s tr (replaceCpu s i { s.cpus i with arch := z }) := by
  induction path generalizing s with
  | done => rw [← start]; exact (replaceCpu_self s i).symm ▸ .refl s
  | @next a b z l tr op atPC live eq _ ih =>
    let u := replaceCpu s i { s.cpus i with arch := b }
    have tail := ih u bound (by simp [u, replaceCpu]; rfl)
    rw [show replaceCpu u i { u.cpus i with arch := z } = _ from replace_arch s i b z] at tail
    obtain ⟨x, hx, pc, dec⟩ := (lift_exact ok _ _).mp atPC
    refine .step ⟨op, ⟨x, hx, by rw [pc, start], by rw [bound x hx]; exact dec⟩, ?_⟩ tail
    simp [start, eq, u, live]

/-- The replayed graph keeps the recorded boundaries in increasing order. -/
def boundaries (r : Row) : Bool :=
  (lift (layout r.pc r.body)).any fun g =>
    ascending g && g.map Prod.fst == (layout r.pc r.body).map Slice.pc

/-- From a live entry, each `k` up to the recorded instruction count has one
`k`-step execution of the selected processor. -/
def Bounded (img : Image) (r : Row) : Prop :=
  let code := layout r.pc r.body
  ∃ xs : Plan, xs.length = code.length ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before → ∀ i, let a : State := (s.cpus i).arch
        a.isa.rip = BitVec.ofNat 64 r.pc → a.isa.stopped = false →
        ∀ k, k ≤ code.length →
          let b := after (xs.take k) a
          (∀ tr t, tr.length = k →
            (Steps (selected p (fromBytes code) i) s tr t ↔
              tr = List.replicate k .tau ∧ t = replaceCpu s i { s.cpus i with arch := b })) ∧
          (∀ q, q ∉ footprint (xs.take k) a.isa → b.isa.mem.read q = a.isa.mem.read q) ∧
          (k < code.length → b.isa.stopped = false ∧
            (code.map Slice.pc)[k]? = some b.isa.rip.toNat)

theorem bounded {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspect f text r = true)
    (order : boundaries r = true) : Bounded img r := by
  obtain ⟨_, _, xs, ck, _, _, lifted, textBound⟩ := inspect_sound parsed valid mem ok
  simp only [boundaries, lifted, Option.any_some, Bool.and_eq_true, beq_iff_eq] at order
  obtain ⟨sorted, addresses⟩ := order
  have count : xs.length = (layout r.pc r.body).length := by
    simpa [graph, instructions, chain_length] using congrArg List.length addresses
  refine ⟨xs, count, ?_⟩
  intro before p s loaded i a rip live k le
  have bound := loaded.symm ▸ textBound before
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
    induction ops generalizing pc <;> simp [chain, *]

end Solver.EndToEnd.LinkedWrites
