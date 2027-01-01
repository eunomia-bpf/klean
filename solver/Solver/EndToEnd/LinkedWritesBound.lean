import Solver.EndToEnd.LinkedPrefix

/-! Bound-specific statement for linked ranges with data stores. The shared
prefix machinery lives in `LinkedPrefix`; this file only records the
ascending-boundary check and the per-`k` bounded statement over it. -/
namespace Solver.EndToEnd.LinkedWrites
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 X86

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
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.any_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨extent, _⟩, _⟩, bytes⟩, xs, _, ⟨⟨⟨ck, _⟩, _⟩, lifted⟩⟩ := ok
  simp only [boundaries, lifted, Option.any_some, Bool.and_eq_true, beq_iff_eq] at order
  obtain ⟨sorted, addresses⟩ := order
  have count : xs.length = (layout r.pc r.body).length := by
    simpa [graph, instructions, chain_length] using congrArg List.length addresses
  refine ⟨xs, count, ?_⟩
  intro before p s loaded i a rip live k le
  have bound : Bound (layout r.pc r.body) s.memory := by
    rw [loaded]
    obtain ⟨_, same, bound⟩ := installed (xs := r.body) parsed valid mem extent bytes rfl
    cases Option.some.inj (same.symm.trans parsed)
    exact bound before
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

end Solver.EndToEnd.LinkedWrites
