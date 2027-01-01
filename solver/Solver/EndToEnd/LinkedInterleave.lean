import Solver.Core.Progress
import Solver.EndToEnd.LinkedGraph
import Solver.EndToEnd.LinkedPointer

/-! Linked ranges under interference. Between any two instructions of the
selected CPU, the rest of the machine may change data memory and registers
arbitrarily, provided the instruction pointer, liveness and the bytes still
to be executed survive. No selected step then writes memory. -/
namespace Solver.EndToEnd.LinkedBlock
open Solver.Core Solver.Isa.Jit X86
open Solver.Isa.Jit.Expansion.X64 (fetch)

variable {p : Platform}

/-- What interference must preserve. Nothing else is constrained, apart
from coherence of the shared memory with the ISA view. -/
structure Keeps (i : CpuId) (s t : State p) : Prop where
  pc : (cpu t i).rip = (cpu s i).rip
  live : (cpu s i).stopped = false → (cpu t i).stopped = false
  control : code t i = code s i
  text : fetch (cpu t i).mem (cpu s i).rip (code s i).flatten.length =
    fetch (cpu s i).mem (cpu s i).rip (code s i).flatten.length
  coherent : t.memory = mirror (cpu t i).mem

def shared (p : Platform) (i : CpuId) : MachineSemantics (platform p) where
  step s l t := (machine p i true).step s l t ∨ Keeps i s t

theorem Good.keeps {s t : State p} {i : CpuId} (ok : Good s i) (k : Keeps i s t) :
    Good t i := by
  obtain ⟨_, ck, ready⟩ := ok
  refine ⟨k.coherent, k.control ▸ ck, fun more => ?_⟩
  rw [k.control] at more ⊢
  obtain ⟨live, bytes⟩ := ready more
  exact ⟨k.live live, by rw [k.pc, k.text, bytes]⟩

theorem Good.shared {s u : State p} {i : CpuId} (ok : Good s i)
    (reach : Reachable (shared p i) s u) : Good u i := by
  refine Reachable.invariant_induction (Inv := fun v => Good v i) ok ?_ u reach
  intro v l t good step
  rcases step with own | other
  · have ne : code v i ≠ [] := fun h => by simp [machine, h] at own
    obtain ⟨_, det, _, next, _⟩ := advance good ne
    exact (det l t |>.mp own).2.symm ▸ next
  · exact good.keeps other

/-- Every interleaved state satisfies the sequential contract again. An
unfinished range can also still step, and that step preserves memory. -/
def Interleaved (pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId) (u : State p),
    Reachable (shared p i) (entry s i pc xs) u →
    ContractSatisfied (machine p i true) u (contract p i) ∧
    (code u i ≠ [] → ∃ t, (machine p i true).step u .tau t)

theorem Closed.interleaved {pc : Nat} {xs : Block} (closed : Closed pc xs) :
    Interleaved pc xs := by
  intro p s i u reach
  have good := Good.shared (closed p s i).1.initPre reach
  refine ⟨verified good, fun more => ?_⟩
  obtain ⟨t, det, _⟩ := advance good more
  exact ⟨t, (det _ _).mpr ⟨rfl, rfl⟩⟩

/-- Every linked replay receipt already carries the interleaved property. -/
theorem Receipt.interleaved {pc : Nat} {raw : List UInt8} {xs : Block}
    (r : Receipt pc raw xs) : Interleaved pc xs :=
  Closed.interleaved r.2.2.1

/-- The interference premise admits a byte store by another agent to any
address outside the bytes still to be executed. -/
theorem keeps_poke (s : State p) (i : CpuId) (a : Val) (b : BitVec 8)
    (apart : ∀ j < (code s i).flatten.length, (cpu s i).rip + BitVec.ofNat 64 j ≠ a) :
    Keeps i s (install s i { cpu s i with mem := (cpu s i).mem.write a b } (code s i)) := by
  refine ⟨by simp, fun h => by simpa [Cpu.stopped] using h, by simp, ?_, ?_⟩
  · rw [cpu_install]
    apply List.map_congr_left
    intro j hj
    exact Mem.read_write_ne _ _ _ _ (apart j (List.mem_range.mp hj))
  · rw [cpu_install]
    rfl

/-! ### Counting the selected steps

Both kinds of transition carry the same trace label, so a trace alone cannot
say who moved. `Mixed s n u` records the choice: `n` counts only the steps of
the selected CPU. It says nothing about how often that CPU is scheduled, or
about the number of outside steps. -/

inductive Mixed (p : Platform) (i : CpuId) : State p → Nat → State p → Prop where
  | refl (s : State p) : Mixed p i s 0 s
  | selected {s t u : State p} {l : Label} {n : Nat} :
      (machine p i true).step s l t → Mixed p i t n u → Mixed p i s (n+1) u
  | external {s t u : State p} {n : Nat} :
      Keeps i s t → Mixed p i t n u → Mixed p i s n u

/-- Every finite trace under interference has such a count. -/
theorem Mixed.of_steps {s u : State p} {i : CpuId} {tr : Trace}
    (path : Steps (shared p i) s tr u) : ∃ n, Mixed p i s n u := by
  induction path with
  | refl => exact ⟨0, .refl _⟩
  | step first _ ih =>
    obtain ⟨n, rest⟩ := ih
    rcases first with own | other
    · exact ⟨n+1, .selected own rest⟩
    · exact ⟨n, .external other rest⟩

/-- A counted execution is an execution under interference. -/
theorem Mixed.steps {s u : State p} {i : CpuId} {n : Nat} (path : Mixed p i s n u) :
    ∃ tr, Steps (shared p i) s tr u := by
  induction path with
  | refl => exact ⟨[], .refl _⟩
  | selected own _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .step (.inl own) rest⟩
  | external other _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .step (l := .tau) (.inr other) rest⟩

/-- Selected steps consume the partition; outside steps leave it unchanged. -/
theorem Good.mixed {s u : State p} {i : CpuId} {n : Nat} (ok : Good s i)
    (path : Mixed p i s n u) : Good u i ∧ n + (code u i).length = (code s i).length := by
  induction path with
  | refl => exact ⟨ok, Nat.zero_add _⟩
  | @selected s t u l n own _ ih =>
    have more : code s i ≠ [] := fun h => by simp [machine, h] at own
    obtain ⟨v, det, _, next, _, _, tail⟩ := advance ok more
    obtain ⟨_, rfl⟩ := (det l t).mp own
    obtain ⟨good, count⟩ := ih next
    refine ⟨good, ?_⟩
    have : (code s i).length ≠ 0 := by simpa using more
    rw [tail, List.length_tail] at count
    omega
  | external other _ ih =>
    obtain ⟨good, count⟩ := ih (ok.keeps other)
    exact ⟨good, other.control ▸ count⟩

/-- At most `xs.length` selected steps occur from the entry, however many
outside steps intervene. Below that count the selected CPU can still step. At
that count it cannot, even after further interference. -/
def SelectedBounded (pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId) (n : Nat) (u : State p),
    Mixed p i (entry s i pc xs) n u →
    n ≤ xs.length ∧
    (n < xs.length → ∃ t, (machine p i true).step u .tau t) ∧
    (n = xs.length → ∀ l t, ¬ (machine p i true).step u l t)

theorem Closed.selectedBounded {pc : Nat} {xs : Block} (closed : Closed pc xs) :
    SelectedBounded pc xs := by
  intro p s i n u path
  obtain ⟨good, count⟩ := Good.mixed (closed p s i).1.initPre path
  simp only [entry, code_install] at count
  refine ⟨by omega, fun short => ?_, fun full l t step => ?_⟩
  · have more : code u i ≠ [] := fun h => by simp [h] at count; omega
    obtain ⟨t, det, _⟩ := advance good more
    exact ⟨t, (det _ _).mpr ⟨rfl, rfl⟩⟩
  · have done : code u i = [] := List.length_eq_zero_iff.mp (by omega)
    simp [machine, done] at step

theorem Receipt.selectedBounded {pc : Nat} {raw : List UInt8} {xs : Block}
    (r : Receipt pc raw xs) : SelectedBounded pc xs :=
  Closed.selectedBounded r.2.2.1

end Solver.EndToEnd.LinkedBlock

namespace Solver.EndToEnd.LinkedGraph
open Solver.Core Solver.Binary.Artifact Solver.Machine.Image X86
open LinkedBlock (Block State cpu code mirror install platform)
open Solver.Isa.Jit.Expansion.X64 (fetch)

variable {p : Platform} {i : CpuId} {g : Table}

/-- A back edge can revisit any instruction. Preserve every fetch window,
even when a step changes the data read by the next instruction or its flags. -/
structure Keeps (g : Table) (i : CpuId) (s t : State p) : Prop where
  pc : (cpu t i).rip = (cpu s i).rip
  live : (cpu s i).stopped = false → (cpu t i).stopped = false
  control : code t i = code s i
  text : ∀ a b, (a, b) ∈ g →
    fetch (cpu t i).mem a b.length = fetch (cpu s i).mem a b.length
  coherent : t.memory = mirror (cpu t i).mem

theorem keeps_poke (g : Table) (s : State p) (i : CpuId) (a : Val) (b : BitVec 8)
    (apart : ∀ pc bs, (pc, bs) ∈ g → ∀ j < bs.length, pc + BitVec.ofNat 64 j ≠ a) :
    Keeps g i s (install s i { cpu s i with mem := (cpu s i).mem.write a b } (code s i)) := by
  refine ⟨by simp, fun h => by simpa [Cpu.stopped] using h, by simp, ?_, ?_⟩
  · intro pc bs mem
    rw [LinkedBlock.cpu_install]
    apply List.map_congr_left
    intro j hj
    exact Mem.read_write_ne _ _ _ _ (apart pc bs mem j (List.mem_range.mp hj))
  · rw [LinkedBlock.cpu_install]
    rfl

theorem Good.keeps {s t : State p} (ok : Good g s i) (k : Keeps g i s t) : Good g t i := by
  obtain ⟨_, ck, bytes, ready⟩ := ok
  refine ⟨k.coherent, ck, fun a b h => (k.text a b h).trans (bytes a b h), fun more => ?_⟩
  rw [k.control] at more
  exact ⟨k.live (ready more).1, by rw [k.pc]; exact (ready more).2⟩

def shared (p : Platform) (i : CpuId) (g : Table) (concrete : Bool) :
    MachineSemantics (platform p) where
  step s l t := (machine p i g concrete).step s l t ∨ Keeps g i s t

def sharedSimulation (p : Platform) (i : CpuId) (g : Table) :
    ForwardSim (shared p i g true) (shared p i g false) some where
  rel s t := Good g s i ∧ s = t
  sim := by
    rintro s l t _ ⟨ok, rfl⟩ (own | env)
    · obtain ⟨next, _, _, lifted⟩ := advance ok own
      exact ⟨t, Steps.single (.inl lifted), next, rfl⟩
    · exact ⟨t, Steps.single (.inr env), ok.keeps env, rfl⟩

/-- The guarantee applies to the selected CPU, never to outside stores.
Every finite mixed trace lifts to the graph with the same final state. -/
def Interleaved (g : Table) (s : State p) (i : CpuId) : Prop :=
  ∀ tr t, Steps (shared p i g true) s tr t →
    Steps (shared p i g false) s (mapTrace some tr) t ∧
    ContractSatisfied (machine p i g true) t (contract p i g) ∧
    (code t i ≠ [] → ∃ u, (machine p i g true).step t .tau u)

theorem Good.interleaved {s : State p} (ok : Good g s i) : Interleaved g s i := by
  intro tr t path
  obtain ⟨_, graph, good, rfl⟩ := (sharedSimulation p i g).sound_steps path
    (s₂ := s) ⟨ok, rfl⟩
  exact ⟨graph, verified good, progress good⟩

/-- Start with the loaded virtual image, including data and stack aliases.
No proposed instruction bytes are copied into the initial store. -/
def InterleavedReceipt (f : File) (table slot pc n : Nat) (xs : Block) : Prop :=
  f.function table slot pc n = true ∧ xs.flatten.length = n ∧ xs ≠ [] ∧
  ∃ img, parse f.bytes false = some img ∧ ∀ prior,
    let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : State p) (i : CpuId),
      Interleaved (layout (BitVec.ofNat 64 pc) xs)
        (install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 pc, ms := none } xs) i

theorem replayInterleaved {f : File} {img : Image} {r : Mapping} {table slot pc n : Nat}
    {xs : Block} (parsed : parse f.bytes false = some img)
    (valid : r.ok f) (mem : r.segment f ∈ img.segments)
    (sym : f.function table slot pc n = true)
    (extent : r.base ≤ pc ∧ pc+n ≤ r.base+r.len ∧ xs.flatten.length = n)
    (slice : (f.slice (r.off + (pc-r.base)) n).map UInt8.toBitVec = xs.flatten)
    (ok : accept pc xs = true) : InterleavedReceipt f table slot pc n xs := by
  obtain ⟨lo, hi, len⟩ := extent
  have ne : xs ≠ [] := by intro h; simp [accept, h] at ok
  refine ⟨sym, len, ne, img, parsed, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, fun p s i => Good.interleaved ?_⟩
  apply good_install s i _ ok
  rw [LinkedPointer.fetch_mirror, len, fetch_slice valid mem loaded lo hi, slice]

end Solver.EndToEnd.LinkedGraph

/-! ### Fair exit through a loaded pointer slot

The slot is read once, by the transfer that establishes the entry state.
It must hold the destination at that cut only: later interference may rewrite
it, like any other data outside the instruction windows. Progress needs weak
fairness of the selected CPU after entry. -/
namespace Solver.EndToEnd.LinkedGraph
open Solver.Core Solver.Machine.Image X86
open LinkedBlock (Block State cpu code mirror)
open Solver.Isa.Jit.Expansion.X64 (fetch)

variable {p : Platform} {i : CpuId} {g : Table}

/-- The transitions of the selected CPU, as one fair action. -/
def selected (p : Platform) (i : CpuId) (g : Table) : StepSet (LinkedBlock.platform p) :=
  fun s l t => (machine p i g true).step s l t

/-- A selected transfer which leaves the checked range. -/
def exits (p : Platform) (i : CpuId) (g : Table) : StepSet (LinkedBlock.platform p) :=
  fun s l t => (machine p i g true).step s l t ∧ code t i = []

/-- In a forward graph, every weakly fair run from a checked state takes the
exiting transfer, whatever the interference does to data and registers. -/
theorem Good.fairExit {s : State p} (ok : Good g s i) (up : forwardTable g = true)
    (more : code s i ≠ []) (r : Run (shared p i g true)) (init : r.state 0 = s)
    (fair : r.WeaklyFair (selected p i g)) : ∃ n, r.Takes (exits p i g) n := by
  obtain ⟨n, _, taken⟩ := r.eventually_takes Nat.lt_wfRel.wf (ι := Unit)
    (fun _ => selected p i g) (fun _ => ()) (fun _ => fair)
    (fun k u => Good g u i ∧ code u i ≠ [] ∧ remaining g u i = k) (exits p i g)
    (fun _ u _ held => by
      obtain ⟨v, step⟩ := progress held.1 held.2.1
      exact ⟨.tau, v, .inl step, step⟩)
    (fun k u l v _ held step => by
      obtain ⟨good, alive, rank⟩ := held
      by_cases own : (machine p i g true).step u l v
      · by_cases done : code v i = []
        · exact .inl ⟨own, done⟩
        · exact .inr (.inl ⟨_, rank ▸ remaining_step good up own,
            (advance good own).1, done, rfl⟩)
      · have env : Keeps g i u v := step.resolve_left own
        refine .inr (.inr ⟨⟨good.keeps env, env.control ▸ alive, ?_⟩, own⟩)
        rw [← rank]
        simp only [remaining, env.control, env.pc])
    (n := 0) (k := remaining g s i) (by rw [init]; exact ⟨ok, more, rfl⟩)
  exact ⟨n, taken⟩

/-- The fairness premise is satisfiable from every state. -/
theorem fair_run (p : Platform) (i : CpuId) (g : Table) (s : State p) :
    ∃ r : Run (shared p i g true), r.state 0 = s ∧ r.WeaklyFair (selected p i g) := by
  classical
  let next (u : State p) : State p :=
    if h : ∃ v, (machine p i g true).step u .tau v then Classical.choose h else u
  let state (n : Nat) : State p := Nat.rec s (fun _ u => next u) n
  have own : ∀ u, (∃ v, (machine p i g true).step u .tau v) →
      (machine p i g true).step u .tau (next u) := fun u h => by
    simp only [next, dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨⟨state, fun _ => .tau, fun n => ?_⟩, rfl, fun n enabled => ?_⟩
  · by_cases h : ∃ v, (machine p i g true).step (state n) .tau v
    · exact .inl (.inl (own _ h))
    · exact .inr ⟨rfl, dite_eq_right h⟩
  · obtain ⟨l, v, _, step⟩ := enabled n (Nat.le_refl _)
    obtain rfl : l = .tau := step.1
    have taken := own _ ⟨v, step⟩
    exact ⟨n, Nat.le_refl _, .inl taken, taken⟩

end Solver.EndToEnd.LinkedGraph

namespace Solver.EndToEnd.LinkedPointer
open Solver.Core Solver.Binary.Artifact Solver.Machine.Image X86
open LinkedBlock (Block State code mirror)
open Solver.Isa.Jit.Expansion.X64 (fetch)

/-- From any memory in which the slot names the destination and the
destination holds the checked bytes, every weakly fair interleaved run from the
transfer leaves the range. -/
def FairExit (slot pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId) (m : Mem),
    (pointer slot).load (mirror m) 0 = pc →
    (fetch (mirror m) pc xs.flatten.length).map UInt8.toBitVec = xs.flatten →
    let g := LinkedGraph.layout (BitVec.ofNat 64 pc) xs
    let init := start m slot s i xs
    (∃ r : Run (LinkedGraph.shared p i g true),
      r.state 0 = init ∧ r.WeaklyFair (LinkedGraph.selected p i g)) ∧
    ∀ r : Run (LinkedGraph.shared p i g true), r.state 0 = init →
      r.WeaklyFair (LinkedGraph.selected p i g) → ∃ n, r.Takes (LinkedGraph.exits p i g) n

/-- Back edges are rejected: they carry no exit guarantee. -/
def Row.fairExit (r : Row) : Bool :=
  LinkedGraph.accept r.pc r.body &&
    LinkedGraph.forwardTable (LinkedGraph.layout (BitVec.ofNat 64 r.pc) r.body)

theorem fairExit {slot pc : Nat} {xs : Block} (ok : LinkedGraph.accept pc xs = true)
    (up : LinkedGraph.forwardTable (LinkedGraph.layout (BitVec.ofNat 64 pc) xs) = true) :
    FairExit slot pc xs := by
  intro p s i m target bytes g init
  have good : LinkedGraph.Good g init i := by
    simp only [init, start, target]
    apply LinkedGraph.good_install s i m ok
    rw [fetch_mirror, bytes]
  have more : code init i ≠ [] := by
    have ne : xs ≠ [] := fun h => by simp [LinkedGraph.accept, h] at ok
    simpa only [init, start, LinkedBlock.code_install] using ne
  exact ⟨LinkedGraph.fair_run p i g init, fun r first fair => good.fairExit up more r first fair⟩

/-- The loaded image establishes both entry premises for the reported slot. -/
def SlotExit (img : Image) (r : Row) : Prop :=
  FairExit r.slot r.pc r.body ∧ ∀ prior, let m := store img prior
    (pointer r.slot).load (mirror m) 0 = r.pc ∧
    (fetch (mirror m) r.pc r.body.flatten.length).map UInt8.toBitVec = r.body.flatten

theorem Receipt.slotExit {f : File} {img : Image} {r : Row} (receipt : Receipt f img r)
    (ok : r.fairExit = true) : SlotExit img r := by
  simp only [Row.fairExit, Bool.and_eq_true] at ok
  have ne : r.body ≠ [] := fun h => by simp [LinkedGraph.accept, h] at ok
  refine ⟨fairExit ok.1 ok.2, fun prior => ?_⟩
  have h := receipt.2 prior
  exact ⟨h.2.1, h.2.2.1 ne⟩

theorem batchExits {f : File} {img : Image} {rows : List Row} {flags : List Bool}
    (receipts : ∀ r ∈ rows, Receipt f img r)
    (checked : rows.map Row.fairExit = flags) :
    ∀ k (h : k < rows.length), flags[k]? = some true → SlotExit img rows[k] := by
  subst flags
  intro k h flag
  apply (receipts _ (List.getElem_mem h)).slotExit
  simpa only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some,
    Option.some.injEq] using flag

end Solver.EndToEnd.LinkedPointer
