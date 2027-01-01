import Solver.Certificate.LinkedStack
import Solver.Certificate.LoadMap

/-! Bind a context-sensitive stack graph, including nested call targets,
to one executable mapping of the same file as its entry symbol. -/
namespace Solver.EndToEnd.LinkedStack
open Solver.Core Solver.Machine.Image Solver.Binary.Artifact
open Solver.Certificate.LinkedStack

structure Frame where
  table : Nat
  slot : Nat
  pc : Nat
  extent : Nat
  peak : Nat
  rows : List Row

def Frame.graph (r : Frame) := graphOf r.rows

def inspect (f : File) (seg : Mapping) (r : Frame) : Bool :=
  f.function r.table r.slot r.pc r.extent &&
  Solver.Certificate.LinkedStack.check r.graph r.peak false r.pc &&
  (code r.graph).all fun ((pc, _), bs) =>
    decide (seg.base ≤ pc ∧ pc + bs.length ≤ seg.base + seg.len) &&
    f.slice (seg.off + (pc - seg.base)) bs.length == bs

/-- The initial data stack is arbitrary. All code fetches, even at inner
returns, use physical memory after loading this executable at link addresses. -/
def Receipt (f : File) (img : Image) (r : Frame) : Prop :=
  parse f.bytes false = some img ∧ f.function r.table r.slot r.pc r.extent = true ∧
  ∀ prior, let m := load img prior
    Solver.Certificate.LinkedFlow.Bound (code r.graph) m ∧
    ∀ s : State, context s = some initial → (cpu s).stopped = false →
      (cpu s).rip.toNat = r.pc →
      let t := { s with memory := m }
      ContractSatisfied (machine r.graph) t ((summary r.graph r.peak false).contract r.pc t)

theorem replay {f : File} {img : Image} {seg : Mapping} {r : Frame}
    (parsed : parse f.bytes false = some img)
    (valid : seg.ok f) (mem : seg.segment f ∈ img.segments)
    (ok : inspect f seg r = true) : Receipt f img r := by
  simp only [inspect, Bool.and_eq_true] at ok
  obtain ⟨⟨sym, graph⟩, windows⟩ := ok
  refine ⟨parsed, sym, fun prior => ?_⟩
  have bound : Solver.Certificate.LinkedFlow.Bound (code r.graph) (load img prior) := by
    rintro ⟨⟨pc, flag⟩, bs⟩ member
    have hit := List.all_eq_true.mp windows _ member
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    exact (fetch_slice valid mem (load_loaded (parse_check parsed) prior)
      hit.1.1 hit.1.2).trans hit.2
  exact ⟨bound, fun s start live rip =>
    (verified (addr := r.pc) (bias := 0) graph).1
      { s with memory := load img prior } start live rip bound⟩

end Solver.EndToEnd.LinkedStack
