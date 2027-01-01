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
def InterleavedReceipt (f : File) (table slot pc n extent : Nat) (xs : Block) : Prop :=
  f.function table slot pc extent = true ∧ n ≤ extent ∧ xs.flatten.length = n ∧ xs ≠ [] ∧
  ∃ img, parse f.bytes false = some img ∧ ∀ prior,
    let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : State p) (i : CpuId),
      Interleaved (layout (BitVec.ofNat 64 pc) xs)
        (install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 pc, ms := none } xs) i

theorem replayInterleaved {f : File} {img : Image} {r : Mapping} {table slot pc n size : Nat}
    {xs : Block} (parsed : parse f.bytes false = some img)
    (valid : r.ok f) (mem : r.segment f ∈ img.segments)
    (sym : f.function table slot pc size = true) (within : n ≤ size)
    (extent : r.base ≤ pc ∧ pc+n ≤ r.base+r.len ∧ xs.flatten.length = n)
    (slice : (f.slice (r.off + (pc-r.base)) n).map UInt8.toBitVec = xs.flatten)
    (ok : accept pc xs = true) : InterleavedReceipt f table slot pc n size xs := by
  obtain ⟨lo, hi, len⟩ := extent
  have ne : xs ≠ [] := by intro h; simp [accept, h] at ok
  refine ⟨sym, within, len, ne, img, parsed, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, fun p s i => Good.interleaved ?_⟩
  apply good_install s i _ ok
  rw [LinkedPointer.fetch_mirror, len, fetch_slice valid mem loaded lo hi, slice]

end Solver.EndToEnd.LinkedGraph
