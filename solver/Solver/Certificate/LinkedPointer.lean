import Solver.Certificate.LoadMap
import Solver.Certificate.LinkedGraph
import Solver.Isa.FetchSpan
import Solver.Binary.LinkedTable

/-! Absolute pointers and their destinations share a sequential x86-64 store.
The table load selects RIP. No call-site reachability or runtime fixups are
assumed in the fixed-address image. -/
namespace Solver.EndToEnd.LinkedPointer
open Solver.Core Solver.Binary.Artifact Solver.Machine.Image
open Solver.EndToEnd.LinkedBlock X86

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

/-- Populating the image leaves the original bytes in unmapped holes. -/
theorem store_outside {img : Image} (prior : Mem) (a : UInt64)
    (outside : Solver.Machine.Image.find img a.toNat = none) :
    mirror (store img prior) a = mirror prior a := by
  have same : load img (mirror prior) a = mirror prior a := by simp [load, outside]
  refine Eq.trans ?_ same
  unfold store
  generalize load img (mirror prior) = src at same ⊢
  induction img.segments with
  | nil => exact same.symm
  | cons g gs ih =>
    rw [populate]
    simpa using copy_read src (populate src prior gs) g.base g.size a.toNat (.inr (by simpa using ih))

theorem fetch_mirror (m : Mem) (pc n : Nat) :
    Solver.Isa.Jit.Expansion.X64.fetch m (BitVec.ofNat 64 pc) n =
      (fetch (mirror m) pc n).map UInt8.toBitVec :=
  mirror_fetch m pc n

structure Row where
  slot : Nat
  pc : Nat
  body : Block
  table : Nat
  symbol : Nat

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
    (accept r.pc r.body || LinkedGraph.accept r.pc r.body) &&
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

theorem stable_of_frame {init : State p} {M : MachineSemantics (platform p)} {slot pc : Nat}
    (inv : State p → Prop) (base : inv init)
    (target : (pointer slot).load init.memory 0 = pc)
    (frame : ∀ s l t, inv s → M.step s l t → inv t ∧ t.memory = s.memory) :
    ContractSatisfied M init (stable p slot pc) := by
  have safe := Reachable.invariant_induction (M := M) (init := init)
    (Inv := fun u => inv u ∧ (pointer slot).load u.memory 0 = pc) ⟨base, target⟩
    (fun s l t h step => by
      obtain ⟨next, eq⟩ := frame s l t h.1 step
      exact ⟨next, by rw [eq, h.2]⟩)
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
  · refine stable_of_frame (M := machine p i true)
      (fun u => u = a ∨ code u i = []) (.inl rfl) target ?_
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
  have run := good.execution
  rw [show code a i = xs from code_install ..] at run
  refine ⟨stable_of_frame (M := machine p i true) (fun u => Good u i) good target ?_,
    verified good, run⟩
  intro u l v valid edge
  obtain ⟨next, ⟨_, same⟩, _⟩ := consumption valid edge
  exact ⟨next, same⟩

/-- Branches and cycles preserve the loaded slot at every reachable cut.
Every finite path has the same final state in the lifted graph. -/
def GraphRuns (s : State p) (i : CpuId) (slot pc : Nat) (xs : Block) : Prop :=
  let g := LinkedGraph.layout (BitVec.ofNat 64 pc) xs
  ContractSatisfied (LinkedGraph.machine p i g true) s (stable p slot pc) ∧
  ContractSatisfied (LinkedGraph.machine p i g true) s (LinkedGraph.contract p i g) ∧
  ∀ tr t, Steps (LinkedGraph.machine p i g true) s tr t →
    Steps (LinkedGraph.machine p i g false) s (mapTrace some tr) t

theorem graphRuns {m : Mem} {slot pc : Nat} {xs : Block} (s : State p) (i : CpuId)
    (target : (pointer slot).load (mirror m) 0 = pc)
    (ok : LinkedGraph.accept pc xs = true)
    (bytes : (fetch (mirror m) pc xs.flatten.length).map UInt8.toBitVec = xs.flatten) :
    GraphRuns (start m slot s i xs) i slot pc xs := by
  let a := start m slot s i xs
  let g := LinkedGraph.layout (BitVec.ofNat 64 pc) xs
  have good : LinkedGraph.Good g a i := by
    simp only [a, start, target]
    apply LinkedGraph.good_install s i m ok
    rw [fetch_mirror, bytes]
  refine ⟨stable_of_frame (M := LinkedGraph.machine p i g true)
    (fun u => LinkedGraph.Good g u i) good target ?_, LinkedGraph.verified good, ?_⟩
  · intro u l v valid edge
    obtain ⟨next, _, same, _⟩ := LinkedGraph.advance valid edge
    exact ⟨next, same⟩
  · exact fun _ _ path => ((LinkedGraph.rule p i g).replay good path).1

/-- An empty proposal claims only the landing step. The stronger contract
uses the original loaded store, without copying a proposed body over it. -/
def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  parse f.bytes false = some img ∧
  ∀ prior, let m := store img prior
    Loaded img (mirror m) ∧ (pointer r.slot).load (mirror m) 0 = r.pc ∧
    (r.body ≠ [] →
      (fetch (mirror m) r.pc r.body.flatten.length).map UInt8.toBitVec = r.body.flatten) ∧
    ∀ (p : Platform) (s : State p) (i : CpuId),
      Lands (start m r.slot s i [landing]) i r.slot r.pc ∧
      (r.body ≠ [] → f.function r.table r.symbol r.pc r.body.flatten.length = true ∧
        if accept r.pc r.body then Runs (start m r.slot s i r.body) i r.slot r.pc r.body
        else GraphRuns (start m r.slot s i r.body) i r.slot r.pc r.body)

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
  have body : r.body ≠ [] →
      (fetch (mirror (store img prior)) r.pc r.body.flatten.length).map UInt8.toBitVec =
        r.body.flatten := fun ne => by
    obtain ⟨_, eq⟩ := rest.resolve_left ne
    exact (congrArg (List.map UInt8.toBitVec) (fetch_slice tv tm loaded tl bh)).trans eq
  refine ⟨loaded, target, body, fun _ s i => ⟨lands s i target ?_, fun ne => ?_⟩⟩
  · rw [fetch_slice tv tm loaded tl th, first]
  · obtain ⟨⟨sym, ck⟩, _⟩ := rest.resolve_left ne
    refine ⟨sym, ?_⟩
    split
    · exact runs s i target (by assumption) (body ne)
    · exact graphRuns s i target (ck.resolve_left (by assumption)) (body ne)

/-- A landing alone supplies no bound. A graph must decrease the remaining
node count on every step, including both successors of a conditional. -/
def Row.stepBound (r : Row) : Option Nat :=
  if r.body.isEmpty then none
  else if accept r.pc r.body ||
      LinkedGraph.forwardTable (LinkedGraph.layout (BitVec.ofNat 64 r.pc) r.body) then
    some r.body.length
  else none

/-- Count instructions starting at the RIP read from the loaded slot. -/
def Bounded (img : Image) (r : Row) (n : Nat) : Prop :=
  ∀ prior (p : Platform) (s : State p) (i : CpuId),
    let init := start (store img prior) r.slot s i r.body
    if accept r.pc r.body then BoundedFrom init i n
    else
      let g := LinkedGraph.layout (BitVec.ofNat 64 r.pc) r.body
      g.length = n ∧ LinkedGraph.BoundedFrom g init i

theorem Receipt.bounded {f : File} {img : Image} {r : Row} {n : Nat}
    (receipt : Receipt f img r) (limit : r.stepBound = some n) : Bounded img r n := by
  simp only [Row.stepBound, List.isEmpty_iff, Bool.or_eq_true] at limit
  split at limit
  · contradiction
  next ne =>
    split at limit
    next rank =>
      cases limit
      intro prior p s i init
      have run := (((receipt.2 prior).2.2.2 p s i).2 ne).2
      split
      next linear =>
        rw [ite_eq_left linear] at run
        have good : Good init i := run.2.1.initPre
        simpa only [init, start, code_install] using good.bounded
      next graph =>
        rw [ite_eq_right graph] at run
        exact ⟨LinkedGraph.layout_length ..,
          LinkedGraph.Good.bounded run.2.1.initPre (rank.resolve_left graph)⟩
    · contradiction

/-- Check each reported instruction count against the corresponding slot,
including repeated destinations and unbounded rows in the same batch. -/
theorem batchBounds {f : File} {img : Image} {rows : List Row} {limits : List (Option Nat)}
    (receipts : ∀ r ∈ rows, Receipt f img r)
    (checked : rows.map Row.stepBound = limits) :
    ∀ k (h : k < rows.length) n, limits[k]? = some (some n) → Bounded img rows[k] n := by
  subst limits
  intro k h n limit
  apply (receipts _ (List.getElem_mem h)).bounded
  simpa only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some,
    Option.some.injEq] using limit

/-! ### Immediate function addresses

A MOV puts a function address in a 64-bit register, and the instruction at that
address lies in the same loaded image. Nothing here says that the site is
reached or that the register is later used as a destination. -/

/-- The register, instruction bytes and function symbol are proposals. -/
structure AddressRow where
  site : Nat
  code : Solver.Isa.Jit.Bytes
  reg : GPR
  pc : Nat
  first : Solver.Isa.Jit.Bytes
  table : Nat
  symbol : Nat
  extent : Nat

def loads (r : AddressRow) : Bool :=
  match decode r.code with
  | some (.mov .q d (.imm v)) => decide (d = r.reg ∧ v = BitVec.ofNat 64 r.pc)
  | _ => false

theorem loads_exact {r : AddressRow} (ok : loads r = true) :
    decode r.code = some (.mov .q r.reg (.imm (BitVec.ofNat 64 r.pc))) := by
  unfold loads at ok
  split at ok <;> try contradiction
  next h =>
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true ok
    exact h

def inspectAddress (f : File) (source text : Mapping) (r : AddressRow) : Bool :=
  decide (source.base ≤ r.site ∧ r.site + r.code.length ≤ source.base + source.len ∧
    text.base ≤ r.pc ∧ r.pc + r.first.length ≤ text.base + text.len ∧
    r.first.length ≤ r.extent ∧ 0 < r.extent) &&
  Solver.Isa.FetchSpan.occupied r.site r.code.length &&
  canonical (BitVec.ofNat 64 (r.site + r.code.length)) &&
  Solver.Isa.FetchSpan.occupied r.pc r.first.length &&
  f.function r.table r.symbol r.pc r.extent &&
  (f.slice (source.off + (r.site - source.base)) r.code.length).map UInt8.toBitVec == r.code &&
  (f.slice (text.off + (r.pc - text.base)) r.first.length).map UInt8.toBitVec == r.first &&
  loads r &&
  (Solver.Binary.decode (r.first.map UInt8.ofBitVec)).isSome

def addressStart (m : Mem) (r : AddressRow) (s : State p) (i : CpuId) : State p :=
  install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 r.site, ms := none } [r.code]

/-- The MOV has exactly one successor. That state holds the function address,
has the same memory, and fetches a decodable instruction through the register. -/
def Transfers (s : State p) (i : CpuId) (r : AddressRow) : Prop :=
  ∃ t, (∀ l u, (machine p i true).step s l u ↔ l = .tau ∧ u = t) ∧
    (machine p i false).step s .tau t ∧
    (cpu t i).regs.get r.reg = BitVec.ofNat 64 r.pc ∧
    (cpu t i).rip = (cpu s i).rip + BitVec.ofNat 64 r.code.length ∧
    (cpu t i).stopped = false ∧
    (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory ∧
    Solver.Isa.Jit.Expansion.X64.fetch (cpu t i).mem ((cpu t i).regs.get r.reg) r.first.length =
      r.first ∧
    (Solver.Binary.decode (r.first.map UInt8.ofBitVec)).isSome = true

private theorem transfers {m : Mem} {r : AddressRow} (s : State p) (i : CpuId)
    (dec : decode r.code = some (.mov .q r.reg (.imm (BitVec.ofNat 64 r.pc))))
    (site : (fetch (mirror m) r.site r.code.length).map UInt8.toBitVec = r.code)
    (target : (fetch (mirror m) r.pc r.first.length).map UInt8.toBitVec = r.first)
    (next : (Solver.Binary.decode (r.first.map UInt8.ofBitVec)).isSome = true) :
    Transfers (addressStart m r s i) i r := by
  have live : (cpu (addressStart m r s i) i).ms = none := by simp [addressStart]
  have mem : (cpu (addressStart m r s i) i).mem = m := by simp [addressStart]
  have rip : (cpu (addressStart m r s i) i).rip = BitVec.ofNat 64 r.site := by simp [addressStart]
  have xs : code (addressStart m r s i) i = [r.code] := code_install ..
  have ram : (addressStart m r s i).memory = mirror m := rfl
  generalize addressStart m r s i = a at live mem rip xs ram ⊢
  have hit : Solver.Isa.Jit.Expansion.X64.fetch (cpu a i).mem (cpu a i).rip r.code.length =
      r.code := by rw [mem, rip, mirror_fetch]; exact site
  let c := (Action.mov .q r.reg (.imm (BitVec.ofNat 64 r.pc))).run r.code.length (cpu a i)
  have exec : c = ((cpu a i).setReg .q r.reg (BitVec.ofNat 64 r.pc)).setRip
      ((cpu a i).rip + BitVec.ofNat 64 r.code.length) := by
    have legal : (Op.mov .q (.reg r.reg) (.imm (BitVec.ofNat 64 r.pc))).lockIllegal = false :=
      (decodeWith_exact dec).2
    simp only [c, Action.run, Action.op, X86.step, Cpu.stopped, live, Option.isSome_none, legal,
      Bool.false_eq_true, ite_false]
    have whole : Value.trunc .q (BitVec.ofNat 64 r.pc) = BitVec.ofNat 64 r.pc := by
      change _ &&& BitVec.allOnes 64 = _
      exact BitVec.and_allOnes
    simp [wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.readOperand, whole]
  have reg : c.regs.get r.reg = BitVec.ofNat 64 r.pc := by
    rw [exec]
    exact Regs.get_set_same ..
  have same : c.mem = m := by rw [exec]; exact mem
  let b := install a i c []
  refine ⟨b, fun l u => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, next⟩
  · simp [machine, xs, hit, dec, b, c]
  · simp [machine, xs, dec, b, c]
  · rw [cpu_install]; exact reg
  · rw [cpu_install, exec]; rfl
  · rw [cpu_install, exec]
    change (cpu a i).ms.isSome = false
    rw [live]; rfl
  · rw [cpu_install, same, mem]
  · change mirror c.mem = a.memory
    rw [same, ram]
  · rw [cpu_install, same, reg, mirror_fetch]; exact target

/-- A range inside one executable load segment. -/
def Executable (img : Image) (a n : Nat) : Prop :=
  ∃ g ∈ img.segments, g.exec = true ∧ g.base ≤ a ∧ a + n ≤ g.base + g.size

def AddressReceipt (f : File) (img : Image) (r : AddressRow) : Prop :=
  parse f.bytes false = some img ∧ f.function r.table r.symbol r.pc r.extent = true ∧
  0 < r.extent ∧ Executable img r.site r.code.length ∧ Executable img r.pc r.first.length ∧
  decode r.code = some (.mov .q r.reg (.imm (BitVec.ofNat 64 r.pc))) ∧
  Solver.Isa.FetchSpan.occupied r.site r.code.length = true ∧
  canonical (BitVec.ofNat 64 (r.site + r.code.length)) = true ∧
  Solver.Isa.FetchSpan.occupied r.pc r.first.length = true ∧
  ∀ prior, let m := store img prior
    Loaded img (mirror m) ∧
    ∀ (p : Platform) (s : State p) (i : CpuId), Transfers (addressStart m r s i) i r

theorem addressBatch {f : File} {img : Image} {source text : Mapping} {rows : List AddressRow}
    (parsed : parse f.bytes false = some img)
    (sv : source.ok f) (sm : source.segment f ∈ img.segments)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : rows.all (inspectAddress f source text) = true) :
    ∀ r ∈ rows, AddressReceipt f img r := by
  intro r hr
  have h := List.all_eq_true.mp ok r hr
  simp only [inspectAddress, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨sl, sh, tl, th, within, sized⟩, source_fetch⟩, successor⟩, entry_fetch⟩,
    sym⟩, here⟩, there⟩, mov⟩, next⟩ := h
  have dec := loads_exact mov
  have exec (g : Mapping) (valid : g.ok f) (mem : g.segment f ∈ img.segments) (a n : Nat)
      (lo : g.base ≤ a) (hi : a + n ≤ g.base + g.len) : Executable img a n :=
    ⟨_, mem, rfl, lo, Nat.le_trans hi (Nat.add_le_add_left valid.2 _)⟩
  refine ⟨parsed, sym, sized, exec source sv sm _ _ sl sh, exec text tv tm _ _ tl th, dec,
    source_fetch, successor, entry_fetch, fun prior => ?_⟩
  have loaded := store_loaded (parse_check parsed) prior
  refine ⟨loaded, fun _ s i => transfers s i dec ?_ ?_ next⟩
  · rw [fetch_slice sv sm loaded sl sh, here]
  · rw [fetch_slice tv tm loaded tl th, there]

end Solver.EndToEnd.LinkedPointer
