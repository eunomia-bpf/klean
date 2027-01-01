import Solver.EndToEnd.LinkedPointer
import Solver.EndToEnd.LinkedGraph

/-! First-transfer graphs can omit instructions after an early RET or JMP.
The symbol and byte partition cover the full extent. Only selected boundaries
may execute, so the entry and every continuing successor must be selected. -/
namespace Solver.EndToEnd.LinkedSparse
open Solver.Core Solver.Binary.Artifact Solver.Machine.Image X86
open Solver.EndToEnd.LinkedBlock Solver.EndToEnd.LinkedGraph

def select (pc : Nat) (body : Block) (addresses : List Nat) : Table :=
  (layout (BitVec.ofNat 64 pc) body).filter fun node => addresses.contains node.1.toNat

def accept (pc : Nat) (body : Block) (addresses : List Nat) : Bool :=
  let g := select pc body addresses
  !body.isEmpty && decide (pc + body.flatten.length ≤ 2^64) &&
    boundary g (BitVec.ofNat 64 pc) && checkTable g

structure Row where
  table : Nat
  symbol : Nat
  pc : Nat
  body : Block
  addresses : List Nat

def Row.graph (x : Row) := select x.pc x.body x.addresses

def inspect (f : File) (text : Mapping) (x : Row) : Bool :=
  let n := x.body.flatten.length
  decide (text.base ≤ x.pc ∧ x.pc + n ≤ text.base + text.len) &&
  f.function x.table x.symbol x.pc n &&
  (f.slice (text.off + (x.pc - text.base)) n).map UInt8.toBitVec == x.body.flatten &&
  accept x.pc x.body x.addresses

def Receipt (f : File) (img : Image) (x : Row) : Prop :=
  parse f.bytes false = some img ∧ f.function x.table x.symbol x.pc x.body.flatten.length = true ∧
  x.body ≠ [] ∧ ∀ prior, let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : State p) (i : CpuId),
      let start := install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 x.pc, ms := none } x.body
      let exec := LinkedGraph.machine p i x.graph true
      ContractSatisfied exec start (LinkedGraph.contract p i x.graph) ∧
      ∀ tr t, Steps exec start tr t →
        Steps (LinkedGraph.machine p i x.graph false) start (mapTrace some tr) t

theorem replay {f : File} {img : Image} {text : Mapping} {x : Row}
    (parsed : parse f.bytes false = some img)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : inspect f text x = true) : Receipt f img x := by
  simp only [inspect, accept, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨lo, hi⟩, sym⟩, eq⟩, ⟨⟨ne, _⟩, entry⟩, checked⟩ := ok
  refine ⟨parsed, sym, by intro h; simp [h] at ne, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, ?_⟩
  intro p s i start exec
  have good : LinkedGraph.Good x.graph start i := by
    simp only [LinkedGraph.Good, start, cpu_install, code_install]
    refine ⟨rfl, checked, ?_, fun _ => ⟨rfl, entry⟩⟩
    intro addr b h
    apply windows (pc := BitVec.ofNat 64 x.pc) (xs := x.body)
      (c := { cpu s i with mem := LinkedPointer.store img prior }) _ addr b (List.mem_filter.mp h).1
    rw [Solver.EndToEnd.LinkedPointer.fetch_mirror, fetch_slice tv tm loaded lo hi, eq]
  refine ⟨LinkedGraph.verified good, ?_⟩
  intro tr t path
  obtain ⟨_, graph, _, rfl⟩ := (LinkedGraph.simulation p i x.graph).sound_steps path
    (s₂ := start) ⟨good, rfl⟩
  exact graph

end Solver.EndToEnd.LinkedSparse
