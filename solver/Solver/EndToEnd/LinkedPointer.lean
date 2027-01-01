import Solver.Certificate.LoadMap
import Solver.EndToEnd.LinkedBlock
import Solver.EndToEnd.LinkedGraph
import Solver.EndToEnd.LinkedTable

/-! Absolute pointers and their destinations share a sequential x86-64 store.
The table load selects RIP. No call-site reachability or runtime fixups are
assumed in the fixed-address image. -/
namespace Solver.EndToEnd.LinkedPointer
open Solver.Core Solver.Binary.Artifact Solver.Machine.Image
open Solver.EndToEnd.LinkedBlock X86
open Solver.Isa.Jit.Expansion.X64 (fetch_append)

private def copy (src : PhysicalMemory) (m : Mem) (base : Nat) : Nat → Mem
  | 0 => m
  | n+1 => (copy src m base n).write (BitVec.ofNat 64 (base+n))
      (src (UInt64.ofNat (base+n))).toBitVec

private theorem copy_read (src : PhysicalMemory) (m : Mem) (base n a : Nat)
    (h : (base ≤ a ∧ a < base+n) ∨ mirror m (UInt64.ofNat a) = src (UInt64.ofNat a)) :
    mirror (copy src m base n) (UInt64.ofNat a) = src (UInt64.ofNat a) := by
  induction n with
  | zero => exact h.resolve_left (by omega)
  | succ n ih =>
    unfold mirror
    rw [copy]
    by_cases eq : UInt64.ofNat a = UInt64.ofNat (base+n)
    · rw [eq, show (UInt64.ofNat (base+n)).toBitVec = BitVec.ofNat 64 (base+n) from rfl,
        Mem.read_write_same]
    · have ne : (UInt64.ofNat a).toBitVec ≠ BitVec.ofNat 64 (base+n) :=
        fun e => eq (UInt64.eq_of_toBitVec_eq e)
      rw [Mem.read_write_ne _ _ _ _ ne]
      apply ih
      have : a ≠ base+n := fun h => eq (congrArg UInt64.ofNat h)
      exact h.imp_left fun _ => by omega

private def populate (src : PhysicalMemory) (prior : Mem) : List Segment → Mem
  | [] => prior
  | g :: gs => copy src (populate src prior gs) g.base g.size

def store (img : Image) (prior : Mem) : Mem :=
  populate (load img (mirror prior)) prior img.segments

theorem store_loaded {img : Image} (ok : Solver.Machine.Image.check img = true) (prior : Mem) :
    Loaded img (mirror (store img prior)) := by
  intro g mem a cov
  refine Eq.trans ?_ (load_loaded ok (mirror prior) g mem a cov)
  unfold store
  generalize load img (mirror prior) = src
  generalize img.segments = gs at mem ⊢
  induction gs with
  | nil => contradiction
  | cons x xs ih =>
    rw [populate]
    apply copy_read
    rcases List.mem_cons.mp mem with rfl | tail
    · exact .inl (by simpa [Segment.covers] using cov)
    · exact .inr (ih tail)

private theorem fetch_mirror (m : Mem) (pc n : Nat) :
    Solver.Isa.Jit.Expansion.X64.fetch m (BitVec.ofNat 64 pc) n =
      (fetch (mirror m) pc n).map UInt8.toBitVec := by
  induction n generalizing pc with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm n 1, fetch_append, ← BitVec.ofNat_add, ih, Nat.add_comm 1 n, fetch]
    simp [Solver.Isa.Jit.Expansion.X64.fetch, List.range_one, mirror]
    rfl

structure Row where
  slot : Nat
  pc : Nat
  body : Block
  table : Nat
  symbol : Nat
  graph : Bool

def pointer (slot : Nat) : LinkedTable.Layout :=
  ⟨slot, 8, 8, 1, LinkedTable.absolute⟩

def landing : Solver.Isa.Jit.Bytes := [0xf3, 0x0f, 0x1e, 0xfa]

def inspect (f : File) (data text : Mapping) (r : Row) : Bool :=
  let n := r.body.flatten.length
  decide (data.base ≤ r.slot ∧ r.slot+8 ≤ data.base+data.len ∧ text.base ≤ r.pc ∧
    r.pc+4 ≤ text.base+text.len ∧ r.pc+n ≤ text.base+text.len ∧ r.pc+4 < 2^64) &&
  LinkedTable.unsigned (f.slice (data.off + (r.slot-data.base)) 8) == r.pc &&
  (f.slice (text.off + (r.pc-text.base)) 4).map UInt8.toBitVec == landing &&
  (r.body.isEmpty || (f.function r.table r.symbol r.pc n &&
      (if r.graph then LinkedGraph.accept r.pc r.body else accept r.pc r.body) &&
    (f.slice (text.off + (r.pc-text.base)) n).map UInt8.toBitVec == r.body.flatten))

variable {p : Platform}

/-- At dispatch, only the slot and the initial memory determine the entry address. -/
def start (m : Mem) (slot : Nat) (s : State p) (i : CpuId) (xs : Block) : State p :=
  let target := (pointer slot).load (mirror m) 0
  install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 target, ms := none } xs

/-- The slot continues to resolve to the same target at every reachable cut,
including after the last transfer. -/
def stable (p : Platform) (slot pc : Nat) : Contract (platform p) where
  pre s := (pointer slot).load s.memory 0 = pc
  post s := (pointer slot).load s.memory 0 = pc
  rely _ _ := True
  guarantee s t := t.memory = s.memory
  traceSafe _ := True

theorem stable_of_frame {M : MachineSemantics (platform p)} {init : State p} {slot pc : Nat}
    (inv : State p → Prop) (base : inv init)
    (target : (pointer slot).load init.memory 0 = pc)
    (frame : ∀ s l t, inv s → M.step s l t → inv t ∧ t.memory = s.memory) :
    ContractSatisfied M init (stable p slot pc) := by
  let proj (s : State p) := (inv s, (pointer slot).load s.memory 0)
  have safe := View.frameLift_sound (M := M) (init := init)
    (Inv := fun a : Prop × Nat => a.1 ∧ a.2 = pc) proj
    (fun a _ b => a.1 → b.1 ∧ b.2 = a.2)
    (fun s l t step => .inr fun h => by
      obtain ⟨next, eq⟩ := frame s l t h step
      exact ⟨next, congrArg (fun m => (pointer slot).load m 0) eq⟩)
    ⟨base, target⟩ (fun _ _ _ h move => ⟨(move h.1).1, (move h.1).2.trans h.2⟩)
  exact ⟨target, fun s l t reach step => (frame s l t (safe s reach).1 step).2,
    fun s reach => (safe s reach).2, fun _ _ _ => trivial⟩

def Lands (s : State p) (i : CpuId) (slot pc : Nat) : Prop :=
  ContractSatisfied (machine p i true) s (stable p slot pc) ∧
  (cpu s i).rip = BitVec.ofNat 64 pc ∧
  ∃ t, (∀ l u, (machine p i true).step s l u ↔ l = .tau ∧ u = t) ∧
    (machine p i false).step s .tau t ∧ t.memory = s.memory ∧
    cpu t i = (cpu s i).setRip (BitVec.ofNat 64 (pc+4))

private theorem lands {m : Mem} {slot pc : Nat} (s : State p) (i : CpuId)
    (target : (pointer slot).load (mirror m) 0 = pc)
    (bytes : (fetch (mirror m) pc 4).map UInt8.toBitVec = landing) :
    Lands (start m slot s i [landing]) i slot pc := by
  let a := start m slot s i [landing]
  have rip : (cpu a i).rip = BitVec.ofNat 64 pc := by simp [a, start, target]
  have live : (cpu a i).ms = none := by simp [a, start]
  have mem : (cpu a i).mem = m := by simp [a, start]
  have xs : code a i = [landing] := code_install ..
  have hit : Solver.Isa.Jit.Expansion.X64.fetch (cpu a i).mem (cpu a i).rip landing.length =
      landing := by rw [mem, rip, fetch_mirror]; exact bytes
  have dec : decode landing = some .landing := rfl
  have exec : Action.landing.run landing.length (cpu a i) =
      (cpu a i).setRip (BitVec.ofNat 64 (pc+4)) := by
    simp [Action.run, Action.op, X86.step, Cpu.stopped, live, rip, landing, BitVec.ofNat_add]
  let b := install a i (Action.landing.run landing.length (cpu a i)) []
  have step : ∀ l u, (machine p i true).step a l u ↔ l = .tau ∧ u = b := by
    simp [machine, xs, hit, dec, b]
  have same : b.memory = a.memory := by
    change mirror (Action.landing.run landing.length (cpu a i)).mem = a.memory
    rw [exec]; exact congrArg mirror mem
  change Lands a i slot pc
  refine ⟨?_, rip, b, step, ?_, same, ?_⟩
  · refine stable_of_frame (fun u => u = a ∨ code u i = []) (.inl rfl) target ?_
    rintro u l v (rfl | done) edge
    · obtain ⟨_, rfl⟩ := (step l v).mp edge
      exact ⟨.inr (code_install ..), same⟩
    · simp [machine, done] at edge
  · simp [machine, xs, dec, b]
  · exact (cpu_install ..).trans exec

def Runs (s : State p) (i : CpuId) (slot pc : Nat) (xs : Block) : Prop :=
  ContractSatisfied (machine p i true) s (stable p slot pc) ∧
  ContractSatisfied (machine p i true) s (contract p i) ∧
  ∃ t, Steps (machine p i true) s (List.replicate xs.length .tau) t ∧
    Steps (machine p i false) s (List.replicate xs.length .tau) t ∧ code t i = []

private theorem runs {m : Mem} {slot pc : Nat} {xs : Block} (s : State p) (i : CpuId)
    (target : (pointer slot).load (mirror m) 0 = pc)
    (ok : accept pc xs = true)
    (bytes : (fetch (mirror m) pc xs.flatten.length).map UInt8.toBitVec = xs.flatten) :
    Runs (start m slot s i xs) i slot pc xs := by
  let a := start m slot s i xs
  have good : Good a i := by
    simp only [Good, a, start, cpu_install, code_install, target, fetch_mirror, bytes]
    exact ⟨rfl, (Bool.and_eq_true_iff.mp ok).2, fun _ => ⟨rfl, trivial⟩⟩
  obtain ⟨t, path, done⟩ := complete good
  rw [show code a i = xs from code_install ..] at path
  obtain ⟨_, lifted, _, rfl⟩ := (simulation p i).sound_steps path (s₂ := a) ⟨good, rfl⟩
  have same : ∀ tr, mapTrace some tr = tr := by
    intro tr
    induction tr <;> simp_all only [mapTrace]
  rw [same] at lifted
  refine ⟨stable_of_frame (fun u => Good u i) good target ?_, verified good, t, path, lifted, done⟩
  intro u l v valid edge
  have cert := verified valid
  exact ⟨cert.reachPost v ⟨_, Steps.single edge⟩, (cert.stepGuar u l v (.refl _) edge).2⟩

/-- A conditional target keeps the slot and memory fixed on every path. Each
reachable running state can step in the checked graph. -/
def Walks (s : State p) (i : CpuId) (slot pc : Nat) (xs : Block) : Prop :=
  let g := LinkedGraph.layout (BitVec.ofNat 64 pc) xs
  ContractSatisfied (LinkedGraph.machine p i g true) s (stable p slot pc) ∧
  ContractSatisfied (LinkedGraph.machine p i g true) s (LinkedGraph.contract p i g) ∧
  ∀ tr t, Steps (LinkedGraph.machine p i g true) s tr t →
    Steps (LinkedGraph.machine p i g false) s (mapTrace some tr) t

private theorem walks {m : Mem} {slot pc : Nat} {xs : Block} (s : State p) (i : CpuId)
    (target : (pointer slot).load (mirror m) 0 = pc)
    (ok : LinkedGraph.accept pc xs = true)
    (bytes : (fetch (mirror m) pc xs.flatten.length).map UInt8.toBitVec = xs.flatten) :
    Walks (start m slot s i xs) i slot pc xs := by
  let a := start m slot s i xs
  let g := LinkedGraph.layout (BitVec.ofNat 64 pc) xs
  simp only [LinkedGraph.accept, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hit : Solver.Isa.Jit.Expansion.X64.fetch (cpu a i).mem (BitVec.ofNat 64 pc)
      xs.flatten.length = xs.flatten := by
    simp only [a, start, cpu_install, fetch_mirror]; exact bytes
  have good : LinkedGraph.Good g a i := by
    refine ⟨?_, ok.2, LinkedGraph.windows hit, fun _ => ?_⟩
    · simp only [a, start, cpu_install]; rfl
    · simp only [a, start, cpu_install, target, g]
      cases xs with
      | nil => simp at ok
      | cons x tail => exact ⟨rfl, LinkedGraph.boundary_iff.mpr ⟨x, List.mem_cons_self ..⟩⟩
  refine ⟨stable_of_frame (fun u => LinkedGraph.Good g u i) good target ?_,
    LinkedGraph.verified good, fun tr t path => ?_⟩
  · intro u l v valid edge
    obtain ⟨next, _, same, _⟩ := LinkedGraph.advance valid edge
    exact ⟨next, same⟩
  · obtain ⟨_, lifted, _, rfl⟩ := (LinkedGraph.simulation p i g).sound_steps path
      (s₂ := a) ⟨good, rfl⟩
    exact lifted

/-- An empty proposal claims only the landing step. The stronger contract
uses the original loaded store, without copying a proposed body over it. -/
def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  parse f.bytes false = some img ∧
  ∀ prior, let m := store img prior
    Loaded img (mirror m) ∧ (pointer r.slot).load (mirror m) 0 = r.pc ∧
    ∀ (p : Platform) (s : State p) (i : CpuId),
      Lands (start m r.slot s i [landing]) i r.slot r.pc ∧
      (r.body ≠ [] → f.function r.table r.symbol r.pc r.body.flatten.length = true ∧
        (r.graph = false → Runs (start m r.slot s i r.body) i r.slot r.pc r.body) ∧
        (r.graph = true → Walks (start m r.slot s i r.body) i r.slot r.pc r.body))

theorem batch {f : File} {img : Image} {data text : Mapping} {rows : List Row}
    (parsed : parse f.bytes false = some img)
    {exec : Bool} (dv : data.ok f) (dm : data.segment f exec ∈ img.segments)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : rows.all (inspect f data text) = true) :
    ∀ r ∈ rows, Receipt f img r := by
  intro r hr
  have h := List.all_eq_true.mp ok r hr
  simp only [inspect, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨dl, dh, tl, th, bh, _⟩, addr⟩, first⟩, rest⟩ := h
  refine ⟨parsed, fun prior => ?_⟩
  have loaded := store_loaded (parse_check parsed) prior
  have target : (pointer r.slot).load (mirror (store img prior)) 0 = r.pc := by
    change LinkedTable.unsigned (fetch _ r.slot 8) = r.pc
    rw [fetch_slice dv dm loaded dl dh, addr]
  refine ⟨loaded, target, fun _ s i => ⟨lands s i target ?_, fun ne => ?_⟩⟩
  · rw [fetch_slice tv tm loaded tl th, first]
  · obtain ⟨⟨sym, ck⟩, eq⟩ := rest.resolve_left ne
    have hit : (fetch (mirror (store img prior)) r.pc r.body.flatten.length).map UInt8.toBitVec =
        r.body.flatten := by rw [fetch_slice tv tm loaded tl bh, eq]
    refine ⟨sym, fun line => ?_, fun branch => ?_⟩
    · exact runs s i target (by simpa [line] using ck) hit
    · exact walks s i target (by simpa [branch] using ck) hit

end Solver.EndToEnd.LinkedPointer
