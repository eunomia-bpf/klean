import Solver.EndToEnd.LinkedPointer

/-! Live entry prefixes on the loaded store. Execution stops immediately
before the successor, which is fetched and decoded but never retired. -/
namespace Solver.EndToEnd.LinkedPrefix
open Solver.Core Solver.Binary.Artifact Solver.Machine.Image Solver.Isa.Jit X86
open Solver.EndToEnd.LinkedBlock
open Solver.Isa.Jit.Expansion.X64 (fetch)

def linear (b : Bytes) : Bool :=
  match decode b with
  | some a => !a.terminal
  | none => false

def payload (b : Bytes) : Bool :=
  match decode b with
  | none | some .landing | some (.nop _) => false
  | _ => true

variable {p : Platform} {i : CpuId} {dst : Val} {next : Bytes}

def Ready (i : CpuId) (dst : Val) (next : Bytes) (s : State p) : Prop :=
  let c := cpu s i
  let xs := code s i
  s.memory = mirror c.mem ∧ c.stopped = false ∧ xs.all linear = true ∧
    c.rip + BitVec.ofNat 64 xs.flatten.length = dst ∧
    fetch c.mem c.rip (xs.flatten ++ next).length = xs.flatten ++ next

theorem advance {s : State p} (ok : Ready i dst next s) (more : code s i ≠ []) :
    ∃ t, (∀ l u, (machine p i true).step s l u ↔ l = .tau ∧ u = t) ∧
      (machine p i false).step s .tau t ∧ Ready i dst next t ∧
      (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory ∧
      code t i = (code s i).tail := by
  obtain ⟨ram, live, ck, endPc, bytes⟩ := ok
  cases h : code s i with
  | nil => contradiction
  | cons x xs =>
    rw [h, List.all_cons] at ck
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ck
    unfold linear at head
    cases d : decode x with
    | none => simp [d] at head
    | some a =>
      have nonterm : a.terminal = false := by simpa [d] using head
      obtain ⟨mem, cont⟩ := a.frame x.length _ live (decodeWith_exact d).2
      obtain ⟨rip, alive⟩ := cont nonterm
      rw [h, List.flatten_cons, List.append_assoc] at bytes
      obtain ⟨front, back⟩ := split_fetch bytes
      rw [h, List.flatten_cons, List.length_append, BitVec.ofNat_add, ← BitVec.add_assoc] at endPc
      refine ⟨install s i (a.run x.length (cpu s i)) xs, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [machine, h, front, d]
      · simp [machine, h, d]
      · simp only [Ready, code_install, cpu_install]
        exact ⟨rfl, alive, tail, by rw [rip]; exact endPc, by rw [rip, mem]; exact back⟩
      · rw [cpu_install, mem]
      · change mirror (a.run x.length (cpu s i)).mem = s.memory
        rw [mem, ram]
      · simp

def simulation (p : Platform) (i : CpuId) (dst : Val) (next : Bytes) :
    ForwardSim (machine p i true) (machine p i false) some where
  rel s t := Ready i dst next s ∧ s = t
  sim := by
    rintro s l t _ ⟨ok, rfl⟩ step
    have ne : code s i ≠ [] := fun h => by simp [machine, h] at step
    obtain ⟨u, det, lifted, ready, _⟩ := advance ok ne
    obtain ⟨rfl, rfl⟩ := (det l t).mp step
    exact ⟨_, Steps.single lifted, ready, rfl⟩

def contract (p : Platform) (i : CpuId) (dst : Val) (next : Bytes) : Contract (platform p) :=
  { LinkedBlock.contract p i with pre := Ready i dst next, post := Ready i dst next }

theorem verified {s : State p} (ok : Ready i dst next s) :
    ContractSatisfied (machine p i true) s (contract p i dst next) := by
  refine Solver.Binary.checked_execution ok (fun _ h => h) (fun _ => trivial) ?_
  intro u l t good step
  have ne : code u i ≠ [] := fun h => by simp [machine, h] at step
  obtain ⟨_, det, _, ready, mem, ram, _⟩ := advance good ne
  obtain ⟨_, rfl⟩ := (det l t).mp step
  exact ⟨ready, mem, ram⟩

structure Row where
  table : Nat
  symbol : Nat
  pc : Nat
  extent : Nat
  body : Block
  next : Bytes

def Row.endpoint (x : Row) := BitVec.ofNat 64 (x.pc + x.body.flatten.length)

def inspect (f : File) (text : Mapping) (x : Row) : Bool :=
  let bs := x.body.flatten ++ x.next
  decide (text.base ≤ x.pc ∧ x.pc + x.extent ≤ text.base + text.len ∧ bs.length ≤ x.extent) &&
  f.function x.table x.symbol x.pc x.extent &&
  (f.slice (text.off + (x.pc - text.base)) bs.length).map UInt8.toBitVec == bs &&
  x.body.all linear && x.body.any payload && (Solver.Binary.decode (x.next.map UInt8.ofBitVec)).isSome

def Receipt (f : File) (img : Image) (x : Row) : Prop :=
  parse f.bytes false = some img ∧ f.function x.table x.symbol x.pc x.extent = true ∧
  (x.body.flatten ++ x.next).length ≤ x.extent ∧ x.body.any payload = true ∧
  ∀ prior, let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : State p) (i : CpuId),
      let start := install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 x.pc, ms := none } x.body
      let tr := List.replicate x.body.length Label.tau
      ContractSatisfied (machine p i true) start (contract p i x.endpoint x.next) ∧
      ∃ t, Steps (machine p i true) start tr t ∧ Steps (machine p i false) start tr t ∧
        code t i = [] ∧ (cpu t i).stopped = false ∧ (cpu t i).rip = x.endpoint ∧
        fetch (cpu t i).mem (cpu t i).rip x.next.length = x.next ∧
        (Solver.Binary.decode (x.next.map UInt8.ofBitVec)).isSome = true

theorem replay {f : File} {img : Image} {text : Mapping} {x : Row}
    (parsed : parse f.bytes false = some img)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : inspect f text x = true) : Receipt f img x := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨lo, hi, fit⟩, sym⟩, eq⟩, ck⟩, work⟩, dec⟩ := ok
  refine ⟨parsed, sym, fit, work, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, ?_⟩
  intro p s i start tr
  have ready : Ready i x.endpoint x.next start := by
    simp only [Ready, start, cpu_install, code_install]
    refine ⟨rfl, rfl, ck, BitVec.ofNat_add .. |>.symm, ?_⟩
    have bound := Nat.le_trans (Nat.add_le_add_left fit x.pc) hi
    rw [LinkedPointer.fetch_mirror, fetch_slice tv tm loaded lo bound, eq]
  have sat := verified ready
  refine ⟨sat, ?_⟩
  have run := complete_of_tail (M := machine p i true) (inv := Ready i x.endpoint x.next) ready
    (fun u good more => by
      obtain ⟨t, det, _, good', _, _, tail⟩ := advance good more
      exact ⟨t, (det _ _).mpr ⟨rfl, rfl⟩, good', tail⟩)
  rw [show code start i = x.body from code_install ..] at run
  obtain ⟨t, path, done⟩ := run
  obtain ⟨_, lifted, final, rfl⟩ := Solver.Binary.replay_steps
    (simulation p i x.endpoint x.next) path (s₂ := start) ⟨ready, rfl⟩
  obtain ⟨_, alive, _, rip, bytes⟩ := final
  simp [done] at rip bytes
  exact ⟨_, path, lifted, done, alive, rip, bytes, dec⟩

end Solver.EndToEnd.LinkedPrefix
