import Solver.EndToEnd.LinkedBound
import Solver.EndToEnd.LinkedPointer

/-! Continue a straight-line transfer in a checked conditional graph.
The destination window is read from the store used to run the source. -/
namespace Solver.EndToEnd.LinkedGraphTail
open Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock
open Solver.Isa.Jit.Expansion.X64 (fetch)

variable {p : Platform} {i : CpuId}

/-- Every finite graph prefix preserves the original loaded memory, even
when a path through the destination returns to an earlier node. -/
def Continuation (init post : State p) (i : CpuId) (pc : Nat) (xs : Block) : Prop :=
  let start := LinkedGraph.resume post i xs
  let g := LinkedGraph.layout (BitVec.ofNat 64 pc) xs
  cpu start i = cpu post i ∧ start.memory = post.memory ∧
  LinkedGraph.Runs start i pc xs ∧
  ∀ tr t, Steps (LinkedGraph.machine p i g true) start tr t →
    (cpu t i).mem = (cpu init i).mem ∧ t.memory = init.memory

theorem continuation {init post : State p} {pc : Nat} {xs : Block} {tr : Trace}
    (good : Good init i) (path : Steps (machine p i true) init tr post)
    (live : (cpu post i).stopped = false) (atPC : (cpu post i).rip = BitVec.ofNat 64 pc)
    (ok : LinkedGraph.accept pc xs = true)
    (hit : fetch (cpu init i).mem (BitVec.ofNat 64 pc) xs.flatten.length = xs.flatten) :
    Continuation init post i pc xs := by
  obtain ⟨ready, _, mem, ram⟩ := good.steps path
  rw [← mem] at hit
  obtain ⟨same, store, graph⟩ := LinkedGraph.follow ok ready.1 live atPC hit
  refine ⟨same, store, graph, fun _ _ suffixPath => ?_⟩
  obtain ⟨_, data, phys⟩ := graph.2.2 _ _ suffixPath
  rw [same] at data
  exact ⟨data.trans mem, phys.trans (store.trans ram)⟩

/-- Read the displacement with the shared instruction decoder. -/
def transfers (pc dst : Val) : Block → Bool
  | [] => false
  | b :: bs =>
    let next := pc + BitVec.ofNat 64 b.length
    if bs.isEmpty then
      match decode b with
      | some (.jump d) => canonical dst && next + d == dst
      | _ => false
    else transfers next dst bs

theorem arrives {s t : State p} {dst : Val} {tr : Trace}
    (good : Good s i) (jump : transfers (cpu s i).rip dst (code s i) = true)
    (path : Steps (machine p i true) s tr t) (done : code t i = []) :
    (cpu t i).stopped = false ∧ (cpu t i).rip = dst := by
  induction path with
  | refl => simp [done, transfers] at jump
  | @step s u t l tr first rest ih =>
    have more : code s i ≠ [] := fun h => by simp [machine, h] at first
    obtain ⟨v, det, lifted, next, _, _, tail⟩ := advance good more
    obtain ⟨_, rfl⟩ := (det l u).mp first
    have live := (good.2.2 more).1
    have ck := good.2.1
    cases h : code s i with
    | nil => contradiction
    | cons b bs =>
      rw [h, check] at ck
      rw [h, transfers] at jump
      rw [h, List.tail_cons] at tail
      have run := lifted.2
      rw [h] at run
      cases d : decode b with
      | none => simp [d] at ck
      | some a =>
        simp only [d, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ck
        simp only [d, Bool.false_eq_true, ite_false] at run
        cases bs with
        | nil =>
          have ended : t = u := by
            cases rest with
            | refl => rfl
            | step edge _ => simp [machine, tail] at edge
          rw [ended, run, cpu_install]
          cases a <;> simp [d] at jump
          rename_i disp
          have legal : (Op.jmp (.rel disp)).lockIllegal = false := rfl
          simp only [Action.run, Action.op, X86.step, live, legal, Bool.false_eq_true,
            ite_false, Cpu.setRipChecked, jump.2, jump.1, ite_true]
          exact ⟨live, trivial⟩
        | cons b' bs =>
          apply ih next _ done
          obtain ⟨rip, _⟩ := (a.frame b.length _ live ck.1.1).2 ck.1.2
          rw [tail, run, cpu_install, rip]
          exact jump

open Solver.Binary.Artifact Solver.Machine.Image
open Solver.EndToEnd.LinkedPointer (store store_loaded fetch_mirror)

structure Range where
  pc : Nat
  body : Block
  table : Nat
  symbol : Nat

def Range.inspect (r : Range) (f : File) (m : Mapping) : Bool :=
  let n := r.body.flatten.length
  decide (m.base ≤ r.pc ∧ r.pc + n ≤ m.base + m.len) &&
  f.function r.table r.symbol r.pc n &&
  (f.slice (m.off + (r.pc - m.base)) n).map UInt8.toBitVec == r.body.flatten

theorem Range.loaded {f : File} {img : Image} {m : Mapping} {r : Range} {mem : Mem}
    (valid : m.ok f) (segment : m.segment f ∈ img.segments)
    (loaded : Loaded img (mirror mem)) (ok : r.inspect f m = true) :
    f.function r.table r.symbol r.pc r.body.flatten.length = true ∧
    fetch mem (BitVec.ofNat 64 r.pc) r.body.flatten.length = r.body.flatten := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨lo, hi⟩, sym⟩, bytes⟩ := ok
  exact ⟨sym, by rw [fetch_mirror, fetch_slice valid segment loaded lo hi, bytes]⟩

def conditional (xs : Block) : Bool :=
  xs.any fun b => match LinkedGraph.decodeNode b with
    | some (.branch ..) => true
    | _ => false

def inspect (f : File) (a b : Mapping) (r : Range × Range) : Bool :=
  let (src, dst) := r
  src.inspect f a && dst.inspect f b && accept src.pc src.body &&
    transfers (BitVec.ofNat 64 src.pc) (BitVec.ofNat 64 dst.pc) src.body &&
    conditional dst.body && LinkedGraph.accept dst.pc dst.body

def start (s : State p) (i : CpuId) (m : Mem) (src : Range) : State p :=
  install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 src.pc, ms := none } src.body

def Receipt (f : File) (img : Image) (src dst : Range) : Prop :=
  parse f.bytes false = some img ∧
  f.function src.table src.symbol src.pc src.body.flatten.length = true ∧
  f.function dst.table dst.symbol dst.pc dst.body.flatten.length = true ∧
  conditional dst.body = true ∧
  ∀ prior, let m := store img prior
    Loaded img (mirror m) ∧
    ∀ (p : Platform) (s : State p) (i : CpuId),
      let init := start s i m src
      ContractSatisfied (machine p i true) init (contract p i) ∧
      (∃ t, Steps (machine p i true) init (List.replicate src.body.length .tau) t ∧
        code t i = []) ∧
      ∀ tr t, Steps (machine p i true) init tr t → code t i = [] →
        (cpu t i).rip = BitVec.ofNat 64 dst.pc ∧ Continuation init t i dst.pc dst.body

theorem batch {f : File} {img : Image} {a b : Mapping} {rows : List (Range × Range)}
    (parsed : parse f.bytes false = some img)
    (av : a.ok f) (am : a.segment f ∈ img.segments)
    (bv : b.ok f) (bm : b.segment f ∈ img.segments)
    (ok : rows.all (inspect f a b) = true) :
    ∀ r ∈ rows, Receipt f img r.1 r.2 := by
  rintro ⟨src, dst⟩ member
  have h := List.all_eq_true.mp ok _ member
  simp only [inspect, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hs, hd⟩, linear⟩, jump⟩, branch⟩, graph⟩ := h
  have loaded := store_loaded (parse_check parsed)
  have source := fun prior => Range.loaded av am (loaded prior) hs
  have target := fun prior => Range.loaded bv bm (loaded prior) hd
  refine ⟨parsed, (source {}).1, (target {}).1, branch, fun prior => ⟨loaded prior, ?_⟩⟩
  intro p s i init
  have good : Good init i := by
    simp only [Good, init, start, cpu_install, code_install]
    exact ⟨rfl, (Bool.and_eq_true_iff.mp linear).2, fun _ => ⟨rfl, (source prior).2⟩⟩
  have done := complete good
  rw [show code init i = src.body from code_install ..] at done
  refine ⟨verified good, done, fun tr t path empty => ?_⟩
  have edge : transfers (cpu init i).rip (BitVec.ofNat 64 dst.pc) (code init i) = true := by
    simpa only [init, start, cpu_install, code_install] using jump
  obtain ⟨live, rip⟩ := arrives good edge path empty
  refine ⟨rip, continuation good path live rip graph ?_⟩
  simpa only [init, start, cpu_install] using (target prior).2

end Solver.EndToEnd.LinkedGraphTail
