import Solver.EndToEnd.LinkedBound
import Solver.EndToEnd.LinkedPointer
import Solver.Certificate.LinkedStep

/-! Successful near returns on forward linked graphs. The caller supplies a
canonical continuation in the entry store, after the code has been loaded.
Both the fetches and the final stack read use that store. -/
namespace Solver.EndToEnd.LinkedReturn
open Solver.Core Solver.Isa.Jit X86 Solver.Certificate
open Solver.EndToEnd.LinkedBlock Solver.EndToEnd.LinkedGraph

/-- Reuse the scalar frame only for an exact match of the issued operation. -/
def preservesStack (op : Op) : Bool :=
  match LinkedFlow.classify op with
  | some (.plain d inst) => inst.valid && decide (d ≠ .rsp) && decide (inst.op d = op)
  | _ => false

def allowed : Node → Bool
  | .branch .. => true
  | .scalar a => if a.terminal then decide (a.op = .ret) else preservesStack a.op

def checkReturns (g : Table) : Bool :=
  g.all fun (_, b) => (decodeNode b).any allowed

theorem keeps {op : Op} {c : Cpu} (n : Nat) (live : c.stopped = false)
    (legal : op.lockIllegal = false) (ok : preservesStack op = true) :
    (X86.step ⟨op, n⟩ c).regs.get .rsp = c.regs.get .rsp := by
  unfold preservesStack at ok
  split at ok
  · rename_i d inst _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨valid, ne⟩, rfl⟩ := ok
    exact (LinkedFlow.scalar_frame d inst n c live legal valid).2.2.2 ne
  · contradiction

def returned (sp target : Val) (c : Cpu) : Prop :=
  c.stopped = false ∧ c.rip = target ∧ c.regs.get .rsp = sp + 8

theorem effect {a : Node} {c : Cpu} {g : Table} {n : Nat}
    (live : c.stopped = false) (canon : canonical (LinkedFlow.saved c) = true)
    (valid : a.checkAt g (c.rip + BitVec.ofNat 64 n) = true) (ok : allowed a = true) :
    if a.done then returned (c.regs.get .rsp) (LinkedFlow.saved c) (a.run n c)
    else (a.run n c).regs.get .rsp = c.regs.get .rsp := by
  cases a with
  | scalar a =>
    simp only [Node.checkAt, Bool.and_eq_true, Bool.not_eq_true'] at valid
    simp only [allowed, Node.done, Node.run, Action.run] at ok ⊢
    by_cases done : a.terminal = true <;> simp only [done, ↓reduceIte] at ok ⊢
    · have ret : a.op = .ret := of_decide_eq_true ok
      unfold LinkedFlow.saved at canon
      simp only [ret, X86.step, live, canon, show Op.ret.lockIllegal = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact ⟨live, rfl, by simp [Cpu.setReg, Value.writeView]⟩
    · exact keeps n live (by simpa using valid.2) ok
  | branch cc d =>
    simp only [Node.checkAt, Bool.and_eq_true] at valid
    simp only [Node.done, Node.run, X86.step, live, Cpu.setRipChecked, valid.2,
      show (Op.jcc cc d).lockIllegal = false from rfl, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

variable {p : Platform} {i : CpuId} {g : Table}

def frame (i : CpuId) (initial s : State p) : Prop :=
  (cpu s i).mem = (cpu initial i).mem ∧ s.memory = initial.memory ∧
  if code s i = [] then returned ((cpu initial i).regs.get .rsp) (LinkedFlow.saved (cpu initial i)) (cpu s i)
  else (cpu s i).regs.get .rsp = (cpu initial i).regs.get .rsp

theorem preserve {initial s t : State p} {l : Label}
    (canon : canonical (LinkedFlow.saved (cpu initial i)) = true)
    (checked : checkReturns g = true) (ok : Good g s i) (inv : frame i initial s)
    (step : (LinkedGraph.machine p i g true).step s l t) : frame i initial t := by
  obtain ⟨_, mem, ram, _, more, b, hit, run⟩ := LinkedGraph.advance ok step
  obtain ⟨same, flat, sp⟩ := inv
  rw [ite_eq_right more] at sp
  have saved : LinkedFlow.saved (cpu s i) = LinkedFlow.saved (cpu initial i) := by
    simp only [LinkedFlow.saved, Cpu.readMem, sp, same]
  refine ⟨mem.trans same, ram.trans flat, ?_⟩
  have valid := List.all_eq_true.mp ok.2.1 _ hit
  have safe := List.all_eq_true.mp checked _ hit
  cases h : decodeNode b with
  | none => simp [h] at valid
  | some a =>
    simp only [Bool.false_eq_true, ite_false, h, Option.any_some] at valid safe run
    have result := effect (ok.2.2.2 more).1 (saved.symm ▸ canon) valid safe
    subst t
    rw [cpu_install, code_install, ← sp, ← saved]
    by_cases hd : a.done = true
    · rw [ite_eq_left hd] at result ⊢
      rw [ite_eq_left rfl]
      exact result
    · rw [ite_eq_right hd] at result ⊢
      rw [ite_eq_right more]
      exact result

theorem finish {s : State p} (ok : Good g s i) (up : forwardTable g = true) :
    ∃ tr t, Steps (LinkedGraph.machine p i g true) s tr t ∧ code t i = [] := by
  by_cases done : code s i = []
  · exact ⟨[], s, .refl _, done⟩
  obtain ⟨u, first⟩ := progress ok done
  have less := remaining_step ok up first
  obtain ⟨tr, t, rest, exit⟩ := finish (LinkedGraph.advance ok first).1 up
  exact ⟨.tau :: tr, t, .step first rest, exit⟩
termination_by remaining g s i

def Closed (g : Table) (start : State p) (i : CpuId) : Prop :=
  let m := LinkedGraph.machine p i g true
  ContractSatisfied m start (LinkedGraph.contract p i g) ∧
    ∀ tr t, Steps m start tr t →
      Steps (LinkedGraph.machine p i g false) start (mapTrace some tr) t ∧
      tr.length ≤ g.length ∧ frame i start t ∧
      ∃ rest u, Steps m t rest u ∧ code u i = []

theorem verified {start : State p} (ok : Good g start i) (more : code start i ≠ [])
    (up : forwardTable g = true) (checked : checkReturns g = true)
    (canon : canonical (LinkedFlow.saved (cpu start i)) = true) : Closed g start i := by
  refine ⟨LinkedGraph.verified ok, ?_⟩
  intro tr t path
  obtain ⟨_, lifted, _, rfl⟩ := (LinkedGraph.simulation p i g).sound_steps path
    (s₂ := start) ⟨ok, rfl⟩
  obtain ⟨good, steps, _⟩ := LinkedGraph.Good.forward_steps ok up path
  have bound : remaining g start i ≤ g.length := by
    rw [remaining, ite_eq_right more]
    exact List.countP_le_length
  refine ⟨lifted, by omega, ?_, finish good up⟩
  have inv : Good g t i ∧ frame i start t := by
    refine path.invariant_induction (Inv := fun u => Good g u i ∧ frame i start u)
      ?_ ⟨ok, rfl, rfl, by rw [ite_eq_right more]⟩
    intro u l v h step
    exact ⟨(LinkedGraph.advance h.1 step).1, preserve canon checked h.1 h.2 step⟩
  exact inv.2

open Solver.Binary.Artifact Solver.Machine.Image

structure Row where
  table : Nat
  symbol : Nat
  pc : Nat
  body : Block
  /-- Size of the function symbol. The checked body is a prefix of it. -/
  extent : Nat

def Row.graph (r : Row) : Table := layout (BitVec.ofNat 64 r.pc) r.body

def inspect (f : File) (text : Mapping) (r : Row) : Bool :=
  let n := r.body.flatten.length
  decide (text.base ≤ r.pc ∧ r.pc + n ≤ text.base + text.len) && decide (n ≤ r.extent) &&
    f.function r.table r.symbol r.pc r.extent &&
    (f.slice (text.off + (r.pc - text.base)) n).map UInt8.toBitVec == r.body.flatten &&
    LinkedGraph.accept r.pc r.body && forwardTable r.graph && checkReturns r.graph

/-- Populate the virtual image once. Data loads and RET see the loaded
segments even when they alias the entry stack. -/
def start (r : Row) (m : Mem) (s : State p) (i : CpuId) : State p :=
  install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 r.pc, ms := none } r.body

def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  parse f.bytes false = some img ∧ f.function r.table r.symbol r.pc r.extent = true ∧
  r.body.flatten.length ≤ r.extent ∧
  ∀ prior, let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : State p) (i : CpuId),
      let initial := start r m s i
      canonical (LinkedFlow.saved (cpu initial i)) = true → Closed r.graph initial i

theorem replay {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspect f text r = true) :
    Receipt f img r := by
  simp only [inspect, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨lo, hi⟩, prefixed⟩, sym⟩, bytes⟩, accept⟩, up⟩, checked⟩ := ok
  have ne : r.body ≠ [] := by intro e; simp [LinkedGraph.accept, e] at accept
  refine ⟨parsed, sym, prefixed, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, ?_⟩
  intro p s i initial canon
  have fetch : Expansion.X64.fetch (cpu initial i).mem (BitVec.ofNat 64 r.pc)
      r.body.flatten.length = r.body.flatten := by
    simp only [initial, start, cpu_install, LinkedPointer.fetch_mirror,
      fetch_slice valid mem loaded lo hi, bytes]
  have good : Good r.graph initial i := by
    have := good_install s i (LinkedPointer.store img prior) accept
      (by simpa only [initial, start, cpu_install] using fetch)
    exact this
  exact verified good (by simpa only [initial, start, code_install] using ne) up checked canon

end Solver.EndToEnd.LinkedReturn
