import Solver.EndToEnd.LinkedGraph
import Solver.EndToEnd.LinkedWrites

/-! Data write footprints over linked x86-64 control flow. Both arms of each
conditional branch land at checked instruction boundaries. Every finite trace,
including any number of passes over a back edge, preserves all bytes outside the
spans computed from the states it visits. The invocation ends on RET or direct
JMP.

The instruction port reads the fixed table bytes, which the receipt binds to the
ELF load image; stores into those addresses do not change later fetches. Nothing
here states write exclusion or termination. -/
namespace Solver.EndToEnd.LinkedGraphWrites
open Solver.Core Solver.Isa.Jit X86
open Solver.EndToEnd.LinkedBlock (State cpu code mirror install platform cpu_install
  code_install decodeWith)
open Solver.EndToEnd.LinkedGraph (Table layout boundary boundary_iff)
open Solver.EndToEnd.LinkedWrites (Row classifyOp)

inductive Node where
  | plain (a : LinkedWrites.Action)
  | branch (cc : Cc) (disp : Val)

def Node.op : Node → Op
  | .plain a => a.op
  | .branch cc d => .jcc cc d

def decodeNode := decodeWith (fun
  | .jcc cc d => some (.branch cc d)
  | op => (classifyOp op).map Node.plain) Node.op

def Node.checkAt (g : Table) (next : Val) : Node → Bool
  | .plain a => a.valid && !a.op.lockIllegal && (a.last || boundary g next)
  | .branch cc d => (LinkedGraph.Node.branch cc d).checkAt g next

def checkTable (g : Table) : Bool :=
  g.all fun (pc, b) => match decodeNode b with
    | none => false
    | some a => a.checkAt g (pc + BitVec.ofNat 64 b.length)

def Node.run (n : Nat) (c : Cpu) (a : Node) : Cpu := X86.step ⟨a.op, n⟩ c

def Node.done : Node → Bool
  | .plain a => a.last
  | .branch .. => false

/-- Bytes the instruction stores to, evaluated in the state that retires it. -/
def Node.span (n : Nat) (c : Cpu) : Node → List Val
  | .plain a => a.span n c
  | .branch .. => []

def Node.width : Node → Option Nat
  | .plain (.store z ..) | .plain (.push z _) => some z.bytes
  | _ => none

def Node.isBranch : Node → Bool
  | .branch .. => true
  | _ => false

/-- Static store widths in address order. -/
def widths (g : Table) : List Nat :=
  g.filterMap fun (_, b) => (decodeNode b).bind Node.width

theorem Node.frame {g : Table} {a : Node} {n : Nat} {c : Cpu} (live : c.stopped = false)
    (ok : a.checkAt g (c.rip + BitVec.ofNat 64 n) = true) :
    (∀ q, q ∉ a.span n c → (a.run n c).mem.read q = c.mem.read q) ∧
      (a.done = false → (a.run n c).stopped = false ∧ boundary g (a.run n c).rip = true) := by
  cases a with
  | plain a =>
    simp only [checkAt, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨valid, legal⟩, there⟩ := ok
    obtain ⟨frame, next⟩ := a.frame n c live valid legal
    refine ⟨frame.2, fun more => ?_⟩
    change a.last = false at more
    obtain ⟨rip, alive⟩ := next more
    rw [more, Bool.false_or, ← rip] at there
    exact ⟨alive, there⟩
  | branch cc d =>
    obtain ⟨same, next⟩ := LinkedGraph.Node.frame (a := .branch cc d) live ok
    exact ⟨fun q _ => congrArg (fun m : Mem => m.read q) same, fun _ => next rfl⟩

variable {p : Platform} {i : CpuId} {g : Table}

def Good (g : Table) (s : State p) (i : CpuId) : Prop :=
  s.memory = mirror (cpu s i).mem ∧ checkTable g = true ∧
  (code s i ≠ [] → (cpu s i).stopped = false ∧ boundary g (cpu s i).rip = true)

def next (s : State p) (i : CpuId) (b : Bytes) (a : Node) : State p :=
  install s i (a.run b.length (cpu s i)) (if a.done then [] else code s i)

def machine (p : Platform) (i : CpuId) (g : Table) : MachineSemantics (platform p) where
  step s l t := l = .tau ∧ code s i ≠ [] ∧
    ∃ b, ((cpu s i).rip, b) ∈ g ∧
      match decodeNode b with
      | none => True
      | some a => t = next s i b a

theorem advance {s t : State p} {l : Label} (ok : Good g s i)
    (step : (machine p i g).step s l t) :
    ∃ b a, ((cpu s i).rip, b) ∈ g ∧ decodeNode b = some a ∧ t = next s i b a ∧ Good g t i ∧
      ∀ q, q ∉ a.span b.length (cpu s i) → (cpu t i).mem.read q = (cpu s i).mem.read q := by
  obtain ⟨rfl, more, b, mem, run⟩ := step
  have here := List.all_eq_true.mp ok.2.1 _ mem
  cases dec : decodeNode b with
  | none => simp [dec] at here
  | some a =>
    simp only [dec] at run here
    subst t
    obtain ⟨frame, cont⟩ := Node.frame (ok.2.2 more).1 here
    refine ⟨b, a, mem, dec, rfl, ?_, by simpa only [next, cpu_install] using frame⟩
    simp only [Good, next, cpu_install, code_install]
    refine ⟨rfl, ok.2.1, fun ne => cont ?_⟩
    cases hd : a.done
    · rfl
    · simp [hd] at ne

theorem progress {s : State p} (ok : Good g s i) (more : code s i ≠ []) :
    ∃ t, (machine p i g).step s .tau t := by
  obtain ⟨b, mem⟩ := boundary_iff.mp (ok.2.2 more).2
  have checked := List.all_eq_true.mp ok.2.1 _ mem
  cases dec : decodeNode b with
  | none => simp [dec] at checked
  | some a => exact ⟨next s i b a, rfl, more, b, mem, by simp only [dec]⟩

/-- The spans of one finite execution, collected from each visited state. -/
inductive Wrote (p : Platform) (i : CpuId) (g : Table) : State p → List Val → State p → Prop where
  | done (s : State p) : Wrote p i g s [] s
  | step {s t : State p} {w : List Val} {b : Bytes} {a : Node}
      (mem : ((cpu s i).rip, b) ∈ g) (dec : decodeNode b = some a) (more : code s i ≠ [])
      (rest : Wrote p i g (next s i b a) w t) :
      Wrote p i g s (a.span b.length (cpu s i) ++ w) t

theorem Good.footprint {s t : State p} {tr : Trace} (ok : Good g s i)
    (path : Steps (machine p i g) s tr t) :
    Good g t i ∧ ∃ w, Wrote p i g s w t ∧
      ∀ q, q ∉ w → (cpu t i).mem.read q = (cpu s i).mem.read q := by
  induction path with
  | refl => exact ⟨ok, [], .done _, fun _ _ => rfl⟩
  | @step s u t l tr first _ ih =>
    have more : code s i ≠ [] := first.2.1
    obtain ⟨b, a, mem, dec, rfl, good, frame⟩ := advance ok first
    obtain ⟨last, w, wrote, outside⟩ := ih good
    refine ⟨last, _, .step mem dec more wrote, fun q miss => ?_⟩
    rw [List.mem_append, not_or] at miss
    exact (outside q miss.2).trans (frame q miss.1)

def contract (p : Platform) (i : CpuId) (g : Table) : Contract (platform p) where
  pre s := Good g s i
  post s := Good g s i ∧ (code s i ≠ [] → ∃ t, (machine p i g).step s .tau t)
  rely _ _ := True
  guarantee s t := ∃ b a, ((cpu s i).rip, b) ∈ g ∧ decodeNode b = some a ∧
    ∀ q, q ∉ a.span b.length (cpu s i) → (cpu t i).mem.read q = (cpu s i).mem.read q
  traceSafe _ := True

theorem verified {s : State p} (ok : Good g s i) :
    ContractSatisfied (machine p i g) s (contract p i g) := by
  refine Solver.Binary.checked_execution ok (fun _ h => ⟨h, progress h⟩) (fun _ => trivial) ?_
  intro u l t good step
  obtain ⟨b, a, mem, dec, _, last, frame⟩ := advance good step
  exact ⟨last, b, a, mem, dec, frame⟩

def bits (body : List (List UInt8)) : List Bytes := body.map (List.map UInt8.toBitVec)

def accept (pc : Nat) (xs : List Bytes) : Bool :=
  let g := layout (BitVec.ofNat 64 pc) xs
  !xs.isEmpty && checkTable g && !(widths g).isEmpty &&
    g.any fun node => (decodeNode node.2).any Node.isBranch

def entry (s : State p) (i : CpuId) (pc : Nat) (xs : List Bytes) : State p :=
  install s i { cpu s i with rip := BitVec.ofNat 64 pc, ms := none } xs

theorem good_entry {pc : Nat} {xs : List Bytes} (s : State p) (i : CpuId)
    (ok : accept pc xs = true) :
    Good (layout (BitVec.ofNat 64 pc) xs) (entry s i pc xs) i := by
  simp only [accept, Bool.and_eq_true] at ok
  simp only [Good, entry, cpu_install, code_install]
  refine ⟨rfl, ok.1.1.2, fun ne => ?_⟩
  cases xs with
  | nil => contradiction
  | cons b bs => exact ⟨rfl, boundary_iff.mpr ⟨b, List.mem_cons_self ..⟩⟩

open Solver.Machine.Image Solver.Binary.Artifact

def inspect (f : File) (text : Mapping) (r : Row) : Bool :=
  let n := r.body.flatten.length
  decide (text.base ≤ r.pc ∧ r.pc + n ≤ text.base + text.len) && decide (n ≤ r.extent) &&
    f.function r.table r.symbol r.pc r.extent &&
    f.slice (text.off + (r.pc - text.base)) n == r.body.flatten &&
    accept r.pc (bits r.body) &&
    widths (layout (BitVec.ofNat 64 r.pc) (bits r.body)) == r.stores

def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  let xs := bits r.body
  let g := layout (BitVec.ofNat 64 r.pc) xs
  parse f.bytes false = some img ∧ f.function r.table r.symbol r.pc r.extent = true ∧
  r.body.flatten.length ≤ r.extent ∧ widths g = r.stores ∧ widths g ≠ [] ∧
  Installed f r.pc r.body ∧
  ∀ (p : Platform) (s : State p) (i : CpuId),
    let start := entry s i r.pc xs
    ContractSatisfied (machine p i g) start (contract p i g) ∧
    ∀ tr t, Steps (machine p i g) start tr t →
      ∃ w, Wrote p i g start w t ∧
        ∀ q, q ∉ w → (cpu t i).mem.read q = (cpu start i).mem.read q

theorem replay {f : File} {img : Image} {text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img) (valid : text.ok f)
    (mem : text.segment f ∈ img.segments) (ok : inspect f text r = true) :
    Receipt f img r := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨extent, prefixed⟩, sym⟩, bytes⟩, accepted⟩, stores⟩ := ok
  have some_store : widths (layout (BitVec.ofNat 64 r.pc) (bits r.body)) ≠ [] := by
    have h := accepted
    simp only [accept, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    exact h.1.2
  refine ⟨parsed, sym, prefixed, stores, some_store, ?_, ?_⟩
  · exact installed (xs := r.body) parsed valid mem extent bytes rfl
  · intro p s i start
    have good := good_entry s i accepted
    exact ⟨verified good, fun tr t path => (good.footprint path).2⟩

end Solver.EndToEnd.LinkedGraphWrites
