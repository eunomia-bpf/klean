import Solver.EndToEnd.LinkedBound
import Solver.EndToEnd.LinkedInterleave
import Solver.EndToEnd.LinkedPointer
import Solver.Iris.Adequacy
import Solver.Resource.FlowLift

/-! Return-only linked leaves. Every memory counter, including any fixed
per-CPU instance, has the neutral summary. No interrupt flag is used as a
counter. Interference may change the value between selected instructions. -/
namespace Solver.EndToEnd.PreemptionClosure
open Solver.Core Solver.Binary.Artifact Solver.Machine.Image LinkedBlock

def counter (addr width : Nat) (m : PhysicalMemory) : Nat :=
  LinkedTable.unsigned (fetch m addr width)

def summary : Resource.Summary := ⟨0, 0, [0]⟩
def leaf : Resource.Block := ⟨[], [], true, [0]⟩
def tree (pc : Nat) : Resource.Tree := .leaf pc ⟨summary, [leaf]⟩

variable {p : Platform} {i : CpuId} {start : State p}

/-- A fault at the final instruction keeps the invocation frame live. -/
def observe (pc : Nat) (i : CpuId) (read : PhysicalMemory → Nat) (s : State p) :
    Resource.State :=
  ⟨read s.memory, false, if code s i = [] ∧ (cpu s i).stopped = false then [] else [⟨pc, 0, []⟩]⟩

/-- A selected step preserves the caller's fragment even after interference.
No equality between the entry count and a later external write is required. -/
theorem local_step (good : Good start i) (read : PhysicalMemory → Nat)
    {s t : State p} {l : Label} (reach : Reachable (shared p i) start s)
    (step : (machine p i true).step s l t) : Iris.Stable read s t :=
  Iris.preserve read ((verified (good.shared reach)).stepGuar s l t (.refl _) step).2

theorem balance (pc : Nat) (good : Good start i) (more : code start i ≠ [])
    (read : PhysicalMemory → Nat) :
    ContractSatisfied (machine p i true) start
      (Resource.contract (observe pc i read) summary pc leaf (read start.memory)) := by
  have checked : Resource.check (tree pc) = true := by rfl
  have found : (tree pc).lookup pc = some (Resource.Fn.mk summary [leaf]) := by
    simp [tree, Resource.Tree.lookup]
  apply Resource.verified checked pc _ leaf found rfl _ (Nat.zero_le _)
  refine ⟨by simp [observe, more, Resource.initial, leaf], ?_, trivial⟩
  intro s l t reach step
  have live : code s i ≠ [] := fun h => by simp [machine, h] at step
  have eq := (Iris.preserve read ((verified good).stepGuar s l t reach step).2).1
  simp only [observe, eq, live, false_and, ite_false]
  split
  · exact .tail (.refl _) (.ret found rfl rfl)
  · exact .refl _

def Balanced (pc : Nat) (i : CpuId) (start : State p) : Prop :=
  ∀ addr width, let read := counter addr width
    ContractSatisfied (machine p i true) start
      (Resource.contract (observe pc i read) summary pc leaf (read start.memory)) ∧
    (∀ u, Reachable (machine p i true) start u → Iris.Stable read start u) ∧
    (∀ u l v, Reachable (shared p i) start u →
      (machine p i true).step u l v → Iris.Stable read u v)

theorem closed (pc : Nat) (good : Good start i) (more : code start i ≠ []) :
    Balanced pc i start := by
  intro addr width read
  refine ⟨balance pc good more read, ?_, fun _ _ _ => local_step good read⟩
  rintro u ⟨_, path⟩
  exact Iris.preserve read (good.steps path).2.2.2

structure Row where
  pc : Nat
  body : Block
  table : Nat
  symbol : Nat

def inspect (f : File) (text : Mapping) (r : Row) : Bool :=
  let n := r.body.flatten.length
  decide (text.base ≤ r.pc ∧ r.pc+n ≤ text.base+text.len) &&
    f.function r.table r.symbol r.pc n &&
    r.body.getLast? == some [0xc3] && accept r.pc r.body &&
    (f.slice (text.off + (r.pc-text.base)) n).map UInt8.toBitVec == r.body.flatten

def beginAt (r : Row) (m : X86.Mem) (s : State p) (i : CpuId) : State p :=
  install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 r.pc, ms := none } r.body

/-- Both a loaded witness and the universal result for arbitrary data with
the same executable bytes. The last step executes RET, which may fault. -/
def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  parse f.bytes false = some img ∧
  f.function r.table r.symbol r.pc r.body.flatten.length = true ∧
  r.body.getLast? = some [0xc3] ∧
  (∀ prior, let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧
    (fetch (mirror m) r.pc r.body.flatten.length).map UInt8.toBitVec = r.body.flatten) ∧
  ∀ m, (fetch (mirror m) r.pc r.body.flatten.length).map UInt8.toBitVec = r.body.flatten →
    ∀ (p : Platform) (s : State p) (i : CpuId),
      let a := beginAt r m s i
      Balanced r.pc i a ∧
      ∃ t, Steps (machine p i true) a (List.replicate r.body.length .tau) t ∧ code t i = []

theorem batch {f : File} {img : Image} {text : Mapping} {rows : List Row}
    (parsed : parse f.bytes false = some img)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : rows.all (inspect f text) = true) :
    ∀ r ∈ rows, Receipt f img r := by
  intro r hr
  have h := List.all_eq_true.mp ok r hr
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨lo, hi⟩, sym⟩, ret⟩, valid⟩, bytes⟩ := h
  refine ⟨parsed, sym, ret, fun prior => ?_, ?_⟩
  · have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
    exact ⟨loaded, by rw [fetch_slice tv tm loaded lo hi, bytes]⟩
  · intro m hit p s i a
    have good : Good a i := by
      simp only [Good, a, beginAt, cpu_install, code_install, LinkedPointer.fetch_mirror, hit]
      exact ⟨rfl, (Bool.and_eq_true_iff.mp valid).2, fun _ => ⟨rfl, trivial⟩⟩
    have xs : code a i = r.body := code_install ..
    have ne : code a i ≠ [] := by rw [xs]; intro e; simp [e] at ret
    have path := complete good
    rw [xs] at path
    exact ⟨closed r.pc good ne, path⟩

end Solver.EndToEnd.PreemptionClosure
