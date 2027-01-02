import Solver.Certificate.LoadMap
import Solver.Certificate.LinkedGraph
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
  obtain ⟨⟨⟨⟨⟨⟨sl, sh, tl, th, within, sized⟩, sym⟩, here⟩, there⟩, mov⟩, next⟩ := h
  have dec := loads_exact mov
  have exec (g : Mapping) (valid : g.ok f) (mem : g.segment f ∈ img.segments) (a n : Nat)
      (lo : g.base ≤ a) (hi : a + n ≤ g.base + g.len) : Executable img a n :=
    ⟨_, mem, rfl, lo, Nat.le_trans hi (Nat.add_le_add_left valid.2 _)⟩
  refine ⟨parsed, sym, sized, exec source sv sm _ _ sl sh, exec text tv tm _ _ tl th, dec,
    fun prior => ?_⟩
  have loaded := store_loaded (parse_check parsed) prior
  refine ⟨loaded, fun _ s i => transfers s i dec ?_ ?_ next⟩
  · rw [fetch_slice sv sm loaded sl sh, here]
  · rw [fetch_slice tv tm loaded tl th, there]

end Solver.EndToEnd.LinkedPointer

/-! Bounds through internal direct jumps, on the original executable store. -/
namespace Solver.EndToEnd.LinkedRange
open Solver.Binary.LinkedCfg Solver.Core Solver.Binary.Artifact Solver.Machine.Image X86
open Solver.EndToEnd.LinkedBlock Solver.EndToEnd.LinkedGraph

structure Extent where
  base : Nat
  size : Nat

/-- Use the entire symbol, independently of which boundaries were proposed. -/
def internal (e : Extent) (next : Val) : Node → Option Val
  | .scalar (.jump d) =>
    let dst := next + d
    if e.base ≤ dst.toNat ∧ dst.toNat < e.base + e.size then some dst else none
  | _ => none

def finish (e : Extent) (next : Val) (a : Node) : Bool :=
  a.done && (internal e next a).isNone

def successors (e : Extent) (P : Val → Bool) (next : Val) (a : Node) : Bool :=
  a.successors P next && match internal e next a with
  | some dst => canonical dst && P dst
  | none => true

theorem retire {e : Extent} {g : Table} {a : Node} {n : Nat} {c : Cpu}
    (live : c.stopped = false) (ok : a.checkAt g (c.rip + BitVec.ofNat 64 n) = true)
    (P : Val → Bool) (all : successors e P (c.rip + BitVec.ofNat 64 n) a = true)
    (more : finish e (c.rip + BitVec.ofNat 64 n) a = false) :
    (a.run n c).stopped = false ∧ P (a.run n c).rip = true := by
  obtain ⟨ordinary, jump⟩ := Bool.and_eq_true_iff.mp all
  cases h : internal e (c.rip + BitVec.ofNat 64 n) a with
  | none =>
    exact (Node.retire live ok P ordinary).2 (by simpa [finish, h] using more)
  | some dst =>
    rw [h] at jump
    obtain ⟨canon, hit⟩ := Bool.and_eq_true_iff.mp jump
    unfold internal at h
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    cases h
    simp only [Node.run, Action.run, Action.op, X86.step, live, Cpu.setRipChecked, canon]
    exact ⟨live, hit⟩

abbrev Rank := Val → Nat

def lower (g : Table) (r : Rank) (pc dst : Val) : Bool :=
  boundary g dst && decide (0 < r dst ∧ r dst < r pc)

/-- Zero omits a node only when no positive node leads to it. -/
def checkRanks (e : Extent) (g : Table) (r : Rank) : Bool :=
  (decoded g).all fun (pc, next, op) => op.any fun a =>
    r pc == 0 || successors e (lower g r pc) next a

variable {p : Platform} {i : CpuId} {g : Table} {e : Extent} {r : Rank}

def budget (r : Rank) (s : State p) (i : CpuId) : Nat :=
  if code s i = [] then 0 else r (cpu s i).rip

def Ready (g : Table) (r : Rank) (s : State p) (i : CpuId) : Prop :=
  LinkedGraph.Good g s i ∧ (code s i ≠ [] → 0 < r (cpu s i).rip)

theorem advance {s t : State p} {l : Label} (ck : checkRanks e g r = true)
    (ok : Ready g r s i) (step : (LinkedGraph.machine p i g true (finish e)).step s l t) :
    Ready g r t i ∧ budget r t i < budget r s i ∧ (cpu t i).mem = (cpu s i).mem ∧
      t.memory = s.memory ∧ (LinkedGraph.machine p i g false (finish e)).step s l t := by
  obtain ⟨lifted, more, b, a, mem, dec, here, rfl⟩ := checked_step ok.1 step
  have pos := ok.2 more
  have ranks := List.all_eq_true.mp ck _ (List.mem_map_of_mem mem)
  simp only [dec, Option.any_some, beq_iff_eq, Bool.or_eq_true] at ranks
  obtain ⟨ram, table, windows, ready⟩ := ok.1
  have live := (ready more).1
  have same := (Node.frame live here).1
  have ram' : mirror (a.run b.length (cpu s i)).mem = s.memory := by rw [same, ram]
  have next (hd : finish e ((cpu s i).rip + BitVec.ofNat 64 b.length) a = false) :=
    retire live here (lower g r _) (ranks.resolve_left (Nat.ne_of_gt pos)) hd
  simp only [lower, Bool.and_eq_true, decide_eq_true_eq] at next
  refine ⟨?_, ?_, by rw [cpu_install, same], ram', lifted⟩ <;>
    simp only [Ready, LinkedGraph.Good, budget, code_install, cpu_install, ite_eq_right more] <;>
    cases hd : finish e ((cpu s i).rip + BitVec.ofNat 64 b.length) a
  · specialize next hd
    exact ⟨⟨rfl, table, by rw [same]; exact windows, fun _ => ⟨next.1, next.2.1⟩⟩,
      fun _ => next.2.2.1⟩
  · exact ⟨⟨rfl, table, by rw [same]; exact windows, fun ne => (ne rfl).elim⟩,
      fun ne => (ne rfl).elim⟩
  · simpa only [Bool.false_eq_true, ite_false, ite_eq_right more] using (next hd).2.2.2
  · exact pos

theorem rule (p : Platform) (i : CpuId) (ck : checkRanks e g r = true) :
    Rule (LinkedGraph.machine p i g true (finish e)) (LinkedGraph.machine p i g false (finish e))
      (fun s => Ready g r s i) (LinkedBlock.frame i) := by
  intro s l t ok step
  obtain ⟨next, _, mem, ram, lifted⟩ := advance ck ok step
  exact ⟨next, ⟨mem, ram⟩, lifted⟩

def simulation (p : Platform) (i : CpuId) (ck : checkRanks e g r = true) :=
  (rule p i ck).simulation

def contract (p : Platform) (i : CpuId) (e : Extent) (g : Table) (r : Rank) (n : Nat) :
    Contract (platform p) where
  pre s := Ready g r s i ∧ budget r s i = n
  post s := Ready g r s i ∧ (code s i ≠ [] →
    ∃ t, (LinkedGraph.machine p i g true (finish e)).step s .tau t)
  rely _ _ := True
  guarantee := LinkedBlock.frame i
  traceSafe tr := tr.length ≤ n

theorem verified {s : State p} (ck : checkRanks e g r = true) (ok : Ready g r s i) :
    ContractSatisfied (LinkedGraph.machine p i g true (finish e)) s
      (contract p i e g r (budget r s i)) := by
  refine (rule p i ck).verified ok ⟨ok, rfl⟩ (fun _ h => ⟨h, progressWith _ h.1⟩) ?_
  intro tr t path
  exact Nat.le_of_add_right_le ((rule p i ck).ranked (fun u => budget r u i)
    (fun _ _ _ h step => (advance ck h step).2.1) ok path)

def ranks (g : Table) (ns : List Nat) : Rank :=
  fun pc => (((g.map Prod.fst).zip ns).lookup pc).getD 0

structure Row where
  table : Nat
  symbol : Nat
  pc : Nat
  body : Block
  values : List Nat
  steps : Nat

def Row.extent (x : Row) : Extent := ⟨x.pc, x.body.flatten.length⟩
def Row.graph (x : Row) := layout (BitVec.ofNat 64 x.pc) x.body
def Row.rank (x : Row) := ranks x.graph x.values

def hasJump (e : Extent) (g : Table) : Bool :=
  (decoded g).any fun (_, next, op) => op.any fun a => (internal e next a).isSome

def inspect (f : File) (text : Mapping) (x : Row) : Bool :=
  let n := x.body.flatten.length
  decide (text.base ≤ x.pc ∧ x.pc + n ≤ text.base + text.len) &&
  f.function x.table x.symbol x.pc n &&
  (f.slice (text.off + (x.pc - text.base)) n).map UInt8.toBitVec == x.body.flatten &&
  LinkedGraph.accept x.pc x.body && hasJump x.extent x.graph &&
  decide (x.values.length = x.body.length ∧ 0 < x.steps ∧ x.steps ≤ x.body.length ∧
    x.rank (BitVec.ofNat 64 x.pc) = x.steps) && checkRanks x.extent x.graph x.rank

/-- A loaded executable symbol, including its internal direct jumps. -/
def Receipt (f : File) (img : Image) (x : Row) : Prop :=
  parse f.bytes false = some img ∧ f.function x.table x.symbol x.pc x.body.flatten.length = true ∧
  hasJump x.extent x.graph = true ∧
  ∀ prior, let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : State p) (i : CpuId),
      let start := install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 x.pc, ms := none } x.body
      let exec := LinkedGraph.machine p i x.graph true (finish x.extent)
      ContractSatisfied exec start (contract p i x.extent x.graph x.rank x.steps) ∧
      ∀ tr t, Steps exec start tr t →
        Steps (LinkedGraph.machine p i x.graph false (finish x.extent)) start (mapTrace some tr) t

theorem replay {f : File} {img : Image} {text : Mapping} {x : Row}
    (parsed : parse f.bytes false = some img)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : inspect f text x = true) : Receipt f img x := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨lo, hi⟩, sym⟩, eq⟩, accepted⟩, jump⟩, _, pos, _, rank⟩, ck⟩ := ok
  refine ⟨parsed, sym, jump, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, ?_⟩
  intro p s i start exec
  have ready : Ready x.graph x.rank start i := by
    refine ⟨good_install s i _ accepted ?_, ?_⟩
    · rw [LinkedPointer.fetch_mirror, fetch_slice tv tm loaded lo hi, eq]
    · simp only [start, cpu_install, rank]
      exact fun _ => pos
  have cost : budget x.rank start i = x.steps := by
    have ne : x.body ≠ [] := by intro h; simp [LinkedGraph.accept, h] at accepted
    simp [budget, start, ne, rank]
  exact ⟨cost ▸ verified ck ready, fun _ _ path => ((rule p i ck).replay ready path).1⟩

end Solver.EndToEnd.LinkedRange

/-! A taken back edge and its scalar header share the checked table and
the original store. The header falls through and leaves the CPU live. -/
namespace Solver.EndToEnd.LinkedBackedge
open Solver.Core Solver.Isa.Jit X86 Solver.EndToEnd.LinkedBlock
open Solver.EndToEnd.LinkedGraph

variable {p : Platform} {i : CpuId} {g : Table}

theorem backedge_header {s t u : State p} {l : Label}
    (ok : Good g s i)
    (step : (machine p i g true).step s l t)
    (back : (cpu t i).rip.toNat < (cpu s i).rip.toNat)
    (headerScalar : ∀ b a, ((cpu t i).rip, b) ∈ g → decodeNode b = some a →
      ∃ a', a = .scalar a' ∧ a'.terminal = false)
    (headerStep : (machine p i g true).step t .tau u) :
    (cpu u i).mem = (cpu s i).mem ∧ u.memory = s.memory ∧
    (cpu t i).rip.toNat < (cpu s i).rip.toNat ∧
    ∃ b a', ((cpu t i).rip, b) ∈ g ∧ decodeNode b = some (.scalar a') ∧
      a'.terminal = false ∧
      (cpu u i).rip = (cpu t i).rip + BitVec.ofNat 64 b.length ∧
      (cpu u i).stopped = false := by
  obtain ⟨goodT, memT, ramT, _⟩ := advance ok step
  obtain ⟨_, more, b, a, mem, dec, check, rfl⟩ := checked_step goodT headerStep
  obtain ⟨a', rfl, hterm⟩ := headerScalar b a mem dec
  have live : (cpu t i).stopped = false := (goodT.2.2.2 more).1
  have legal : a'.op.lockIllegal = false := by
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp check).2
  obtain ⟨same, next⟩ := Action.frame a' b.length (cpu t i) live legal
  refine ⟨?_, ?_, back, b, a', mem, dec, hterm, ?_⟩
  · simpa only [cpu_install, Node.run] using same.trans memT
  · exact (congrArg mirror same).trans (goodT.1.symm.trans ramT)
  · simpa only [cpu_install, Node.run] using next hterm

/-- The header step exists whenever the invocation has not ended. -/
theorem backedge_header_step {s t : State p}
    (ok : Good g s i)
    (step : (machine p i g true).step s l t)
    (back : (cpu t i).rip.toNat < (cpu s i).rip.toNat)
    (more : code t i ≠ [])
    (headerScalar : ∀ b a, ((cpu t i).rip, b) ∈ g → decodeNode b = some a →
      ∃ a', a = .scalar a' ∧ a'.terminal = false) :
    ∃ u, (machine p i g true).step t .tau u ∧
      (cpu u i).mem = (cpu s i).mem ∧ u.memory = s.memory ∧
      (cpu t i).rip.toNat < (cpu s i).rip.toNat ∧
      ∃ b a', ((cpu t i).rip, b) ∈ g ∧ decodeNode b = some (.scalar a') ∧
        a'.terminal = false ∧
        (cpu u i).rip = (cpu t i).rip + BitVec.ofNat 64 b.length ∧
        (cpu u i).stopped = false := by
  obtain ⟨goodT, _, _, _⟩ := advance ok step
  obtain ⟨u, headerStep⟩ := progress goodT more
  exact ⟨u, headerStep, backedge_header ok step back headerScalar headerStep⟩

end Solver.EndToEnd.LinkedBackedge

/-! Taken conditional edges in one loaded ELF64 image. The claim ends at
the first complete instruction fetch at the destination. -/
namespace Solver.EndToEnd.LinkedExit
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 _root_.X86

structure Entry where
  table : Nat
  slot : Nat
  base : Nat
  size : Nat

structure Exit where
  branch : Slice
  target : Entry
  first : List UInt8

structure Edge extends Exit where
  source : Entry
  body : Control.Body

def Entry.valid (e : Entry) (f : File) : Bool := f.function e.table e.slot e.base e.size

def Edge.code (e : Edge) := layout e.source.base e.body

def Edge.relative (e : Edge) (d : Val) : Val :=
  BitVec.ofNat 64 e.branch.pc + BitVec.ofNat 64 e.branch.bytes.length + d

/-- The shared decoder sign-extends rel8 and rel32. Compare the full RIP,
including the instruction length, before accepting a proposed symbol. -/
def matchesTarget (e : Edge) : Bool :=
  match decode e.branch.bytes with
  | some (.user ⟨.jcc _ d, n⟩) =>
    n == e.branch.bytes.length &&
    canonical (e.relative d) && (e.relative d).toNat == e.target.base
  | _ => false

def inspectSource (f : File) (src : Mapping) (s : Entry) (body : Control.Body) : Bool :=
  s.valid f && decide (src.base ≤ s.base ∧ s.base + s.size ≤ src.base + src.len) &&
  f.slice (src.off + (s.base - src.base)) s.size == body.flatten &&
  body.flatten.length == s.size && (lift (layout s.base body)).isSome

def inspect (f : File) (dst : Mapping) (e : Edge) : Bool :=
  e.target.valid f &&
  decide ((e.target.base < e.source.base ∨ e.source.base + e.source.size ≤ e.target.base) ∧
    dst.base ≤ e.target.base ∧ e.target.base + e.first.length ≤ dst.base + dst.len ∧
    e.first.length ≤ e.target.size) &&
  f.slice (dst.off + (e.target.base - dst.base)) e.first.length == e.first &&
  matchesTarget e && (decode e.first).isSome

/-- Start at the branch with its condition true. The CPU that retires it
fetches the proposed instruction from its resulting RIP in the same text. -/
def Taken (e : Edge) (g : Graph) (cc : Cc) (d : Val) (op : Insn) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : State := (s.cpus i).arch
    s.memory = m → a.isa.rip.toNat = e.branch.pc → a.isa.stopped = false →
    cc.eval a.isa.flags = true →
    ∃ t, (machine p (fromBytes e.code)).step s .tau t ∧
      (machine p (fromGraph g)).step s .tau t ∧
      let b : State := (t.cpus i).arch
      b.isa.stopped = false ∧ b.isa.rip = e.relative d ∧ b.isa.rip.toNat = e.target.base ∧
      fetch t.memory b.isa.rip.toNat e.first.length = e.first ∧
      decode (fetch t.memory b.isa.rip.toNat e.first.length) = some op

theorem taken {e : Edge} {cc : Cc} {d : Val} {op : Insn} {m : PhysicalMemory}
    {g : Graph} (lifted : lift e.code = some g)
    (bound : Bound e.code m) (member : e.branch ∈ e.code)
    (branch : decode e.branch.bytes = some (.user ⟨.jcc cc d, e.branch.bytes.length⟩))
    (canon : canonical (e.relative d) = true) (target : (e.relative d).toNat = e.target.base)
    (hit : fetch m e.target.base e.first.length = e.first) (first : decode e.first = some op) :
    Taken e g cc d op m := by
  intro p s i a mem rip live flags
  let u : Instr := ⟨.jcc cc d, e.branch.bytes.length⟩
  let t := replaceCpu s i { s.cpus i with arch := retire a (X86.step u a.isa) }
  have step : (machine p (fromBytes e.code)).step s .tau t := by
    refine ⟨i, .user u, ⟨e.branch, member, rip.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩
    rw [mem, bound _ member]
    exact branch
  have addr : a.isa.rip + BitVec.ofNat 64 e.branch.bytes.length + d = e.relative d := by
    simp [Edge.relative, ← rip]
  have result : ((t.cpus i).arch : State).isa = a.isa.setRip (e.relative d) := by
    have lock : (Op.jcc cc d).lockIllegal = false := rfl
    simp only [t, replaceCpu, ↓reduceIte, retire, u, X86.step, live, lock, Bool.false_eq_true,
      flags, addr, Cpu.setRipChecked, canon]
    rfl
  refine ⟨t, step, (step_iff lifted (mem.symm ▸ bound)).mp step, ?_⟩
  dsimp only
  rw [result, Cpu.setRip_rip, target, text_preserved step, mem, hit]
  exact ⟨live, rfl, rfl, rfl, first⟩

def Receipt (f : File) (img : Image) (e : Edge) : Prop :=
  parse f.bytes false = some img ∧ e.source.valid f = true ∧ e.target.valid f = true ∧
  e.body.flatten.length = e.source.size ∧ e.branch ∈ e.code ∧
  (e.target.base < e.source.base ∨ e.source.base + e.source.size ≤ e.target.base) ∧
  (∃ dst : Mapping, dst.ok f ∧ dst.segment f true ∈ img.segments ∧
    dst.base ≤ e.target.base ∧ e.target.base + e.first.length ≤ dst.base + dst.len ∧
    e.first.length ≤ e.target.size) ∧
  ∃ g cc d op, lift e.code = some g ∧
    decode e.branch.bytes = some (.user ⟨.jcc cc d, e.branch.bytes.length⟩) ∧
    (e.relative d).toNat = e.target.base ∧ decode e.first = some op ∧
    ∀ prior, let m := load img prior
      Bound e.code m ∧ fetch m e.target.base e.first.length = e.first ∧ Taken e g cc d op m

theorem replay {f : File} {img : Image} {src dst : Mapping} {e : Edge}
    (parsed : parse f.bytes false = some img)
    (sv : src.ok f) (sm : src.segment f ∈ img.segments)
    (dv : dst.ok f) (dm : dst.segment f ∈ img.segments)
    (source : inspectSource f src e.source e.body = true)
    (member : e.branch ∈ e.code) (ok : inspect f dst e = true) : Receipt f img e := by
  simp only [inspectSource, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isSome_iff_exists] at source
  obtain ⟨⟨⟨⟨srcSym, lo, hi⟩, raw⟩, len⟩, g, lifted⟩ := source
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨dstSym, outside, dl, dh, fits⟩, bytes⟩, matchOk⟩, op, first⟩ := ok
  unfold matchesTarget at matchOk
  split at matchOk <;> try contradiction
  next cc d n branch =>
    simp only [Bool.and_eq_true, beq_iff_eq] at matchOk
    obtain ⟨⟨rfl, canon⟩, target⟩ := matchOk
    refine ⟨parsed, srcSym, dstSym, len, member, outside,
      ⟨dst, dv, dm, dl, dh, fits⟩, g, cc, d, op, lifted, branch,
      target, first, fun prior => ?_⟩
    have loaded := load_loaded (parse_check parsed) prior
    have bound : Bound e.code (load img prior) := by
      apply Control.bound_chunks
      rw [len, fetch_slice sv sm loaded lo hi, raw]
    have hit := (fetch_slice dv dm loaded dl dh).trans bytes
    exact ⟨bound, hit, taken lifted bound member branch canon target hit first⟩

def key (x : Slice) := (x.pc, x.bytes)

/-- Check a complete source once even when it has many external exits. -/
theorem batch {f : File} {img : Image} {src dst : Mapping} {s : Entry}
    {body : Control.Body} {exits : List Exit}
    (parsed : parse f.bytes false = some img)
    (sv : src.ok f) (sm : src.segment f ∈ img.segments)
    (dv : dst.ok f) (dm : dst.segment f ∈ img.segments)
    (source : inspectSource f src s body = true)
    (members : (exits.map (fun x => key x.branch)).isSublist
      ((layout s.base body).map key) = true)
    (ok : exits.all (fun x => inspect f dst ⟨x, s, body⟩) = true) :
    ∀ x ∈ exits, Receipt f img ⟨x, s, body⟩ := by
  intro x hx
  have sub := List.isSublist_iff_sublist.mp members
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp (sub.subset (List.mem_map_of_mem hx))
  have same : y = x.branch := by
    cases y
    cases h : x.branch
    rw [h] at eq
    simpa [key] using eq
  exact replay parsed sv sm dv dm source (same ▸ hy) (List.all_eq_true.mp ok x hx)

open Solver.EndToEnd.LinkedBlock (Block mirror install cpu)

/-- The symbol extent fixes the cut. No bytes beyond it are required. -/
def Exclusion (f : File) (img : Image) (e : Entry) (xs : Block) : Prop :=
  parse f.bytes false = some img ∧ e.valid f = true ∧ xs.flatten.length = e.size ∧
  LinkedGraph.acceptExit e.base xs = true ∧
  ∀ prior, let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : LinkedBlock.State p) (i : CpuId),
      let start := install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 e.base, ms := none } xs
      let g := LinkedGraph.layout (BitVec.ofNat 64 e.base) xs
      let cut := LinkedGraph.outside e.base e.size
      let exec := LinkedGraph.machine p i g true (cut := cut)
      ContractSatisfied exec start (LinkedGraph.contract p i g cut) ∧
      ∀ tr t, Steps exec start tr t →
        Steps (LinkedGraph.machine p i g false (cut := cut)) start (mapTrace some tr) t

theorem exclusion {f : File} {img : Image} {src : Mapping} {e : Entry} {xs : Block}
    (parsed : parse f.bytes false = some img)
    (sv : src.ok f) (sm : src.segment f ∈ img.segments)
    (ok : (e.valid f && decide (src.base ≤ e.base ∧ e.base + e.size ≤ src.base + src.len) &&
      (f.slice (src.off + (e.base - src.base)) e.size).map UInt8.toBitVec == xs.flatten &&
      xs.flatten.length == e.size && LinkedGraph.acceptExit e.base xs) = true) :
    Exclusion f img e xs := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨sym, lo, hi⟩, bytes⟩, len⟩, accepted⟩ := ok
  refine ⟨parsed, sym, len, accepted, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, ?_⟩
  intro p s i start g cut exec
  have good : LinkedGraph.Good g start i cut := by
    apply LinkedGraph.good_install
    · unfold cut
      rw [← len]
      exact (Bool.and_eq_true_iff.mp accepted).1
    · rw [LinkedPointer.fetch_mirror, len, fetch_slice sv sm loaded lo hi, bytes]
  exact ⟨LinkedGraph.verified good, fun _ _ path => ((LinkedGraph.rule p i g cut).replay good path).1⟩

/-! Direct jumps inside one symbol. Each receipt starts at the jump and
retires the destination instruction too. Neither needs a partition of the
other bytes in the symbol or a path from its entry. -/

/-- The first and last byte of a window have canonical addresses. -/
def spanOk (x : Slice) : Bool :=
  canonical (BitVec.ofNat 64 x.pc) && canonical (BitVec.ofNat 64 (x.pc + x.bytes.length - 1))

def windows (f : File) (r : Mapping) (e : Entry) (xs : List Slice) : Bool :=
  xs.all fun x => spanOk x &&
    decide (e.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ e.base + e.size ∧
      r.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ r.base + r.len) &&
    f.slice (r.off + (x.pc - r.base)) x.bytes.length == x.bytes

def Within (r : Mapping) (e : Entry) (xs : List Slice) : Prop :=
  ∀ x ∈ xs, spanOk x = true ∧ e.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ e.base + e.size ∧
    r.base ≤ x.pc ∧ x.pc + x.bytes.length ≤ r.base + r.len

theorem windows_sound {f : File} {img : Image} {r : Mapping} {e : Entry} {xs : List Slice}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (ok : windows f r e xs = true) :
    Within r e xs ∧ ∀ prior, Bound xs (load img prior) := by
  simp only [windows, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  refine ⟨fun x hx => ⟨(ok x hx).1.1, (ok x hx).1.2⟩, fun prior x hx => ?_⟩
  obtain ⟨⟨_, _, _, lo, hi⟩, bytes⟩ := ok x hx
  exact (fetch_slice valid seg (load_loaded (parse_check parsed) prior) lo hi).trans bytes

structure Jump where
  src : Slice
  dst : Slice

namespace Jump

def code (j : Jump) := [j.src, j.dst]

def relative (j : Jump) (d : Val) : Val :=
  BitVec.ofNat 64 j.src.pc + BitVec.ofNat 64 j.src.bytes.length + d

def check (j : Jump) : Bool :=
  match decode j.src.bytes, decode j.dst.bytes with
  | some (.user ⟨.jmp (.rel d), n⟩), some (.user _) =>
    n == j.src.bytes.length && canonical (j.relative d) &&
    (j.relative d).toNat == j.dst.pc && (lift j.code).isSome
  | _, _ => false

def inspect (f : File) (r : Mapping) (e : Entry) (j : Jump) : Bool :=
  j.check && windows f r e j.code

/-- Execute the destination with exactly the CPU and text left by the jump.
The second instruction may itself branch, write data or stop the CPU. -/
def Pair (j : Jump) (g : Graph) (u : Instr) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : State := (s.cpus i).arch
    s.memory = m → a.isa.rip.toNat = j.src.pc → a.isa.stopped = false →
    ∃ t v, (machine p (fromBytes j.code)).step s .tau t ∧
      (machine p (fromGraph g)).step s .tau t ∧
      (machine p (fromBytes j.code)).step t .tau v ∧
      (machine p (fromGraph g)).step t .tau v ∧
      let b : State := (t.cpus i).arch
      b.isa.rip.toNat = j.dst.pc ∧ b.isa = a.isa.setRip b.isa.rip ∧
      decode (fetch t.memory b.isa.rip.toNat j.dst.bytes.length) = some (.user u) ∧
      (v.cpus i).arch = retire b (X86.step u b.isa)

theorem execute {j : Jump} {g : Graph} {d : Val} {u : Instr} {m : PhysicalMemory}
    (lifted : lift j.code = some g) (bound : Bound j.code m)
    (branch : decode j.src.bytes = some (.user ⟨.jmp (.rel d), j.src.bytes.length⟩))
    (canon : canonical (j.relative d) = true) (target : (j.relative d).toNat = j.dst.pc)
    (dest : decode j.dst.bytes = some (.user u)) : Pair j g u m := by
  intro p s i a mem rip live
  let jump : Instr := ⟨.jmp (.rel d), j.src.bytes.length⟩
  let t := replaceCpu s i { s.cpus i with arch := retire a (X86.step jump a.isa) }
  have step : (machine p (fromBytes j.code)).step s .tau t := by
    refine ⟨i, .user jump, ⟨j.src, by simp [code], rip.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩
    rw [mem, bound _ (by simp [code])]
    exact branch
  let b : State := (t.cpus i).arch
  have addr : a.isa.rip + BitVec.ofNat 64 j.src.bytes.length + d = j.relative d := by
    simp [relative, ← rip]
  have result : b.isa = a.isa.setRip (j.relative d) := by
    have lock : (Op.jmp (.rel d)).lockIllegal = false := rfl
    simp only [b, t, replaceCpu, ↓reduceIte, retire, jump, X86.step, live, lock,
      Bool.false_eq_true, addr, Cpu.setRipChecked, canon]
    rfl
  have pc : b.isa.rip.toNat = j.dst.pc := by rw [result, Cpu.setRip_rip, target]
  have stable := (text_preserved step).trans mem
  have hit : decode (fetch t.memory j.dst.pc j.dst.bytes.length) = some (.user u) := by
    rw [stable, bound _ (by simp [code]), dest]
  let v := replaceCpu t i { t.cpus i with arch := retire b (X86.step u b.isa) }
  have next : (machine p (fromBytes j.code)).step t .tau v :=
    ⟨i, .user u, ⟨j.dst, by simp [code], pc.symm, hit⟩,
      ⟨by change b.isa.stopped = false; rw [result]; exact live, by simp⟩, rfl, rfl⟩
  refine ⟨t, v, step, (step_iff lifted (mem.symm ▸ bound)).mp step, next,
    (step_iff lifted (stable.symm ▸ bound)).mp next, pc, ?_, ?_, ?_⟩
  · change b.isa = a.isa.setRip b.isa.rip
    rw [result, Cpu.setRip_rip]
  · exact pc.symm ▸ hit
  · simp [v, replaceCpu, b]
    rfl

def Receipt (f : File) (img : Image) (e : Entry) (j : Jump) : Prop :=
  parse f.bytes false = some img ∧ e.valid f = true ∧
  (∃ r : Mapping, r.ok f ∧ r.segment f true ∈ img.segments ∧ Within r e j.code) ∧
  ∃ g d u, lift j.code = some g ∧
    decode j.src.bytes = some (.user ⟨.jmp (.rel d), j.src.bytes.length⟩) ∧
    (j.relative d).toNat = j.dst.pc ∧ decode j.dst.bytes = some (.user u) ∧
    ∀ prior, let m := load img prior
      Bound j.code m ∧ Pair j g u m

theorem replay {f : File} {img : Image} {r : Mapping} {e : Entry} {j : Jump}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (sym : e.valid f = true) (pass : inspect f r e j = true) : Receipt f img e j := by
  simp only [inspect, Bool.and_eq_true] at pass
  obtain ⟨ck, spans⟩ := pass
  obtain ⟨within, bound⟩ := windows_sound parsed valid seg spans
  unfold check at ck
  split at ck <;> try contradiction
  next d n u branch dest =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at ck
    obtain ⟨⟨⟨rfl, canon⟩, target⟩, g, lifted⟩ := ck
    exact ⟨parsed, sym, ⟨r, valid, seg, within⟩, g, d, u, lifted, branch, target, dest,
      fun prior => ⟨bound prior, execute lifted (bound prior) branch canon target dest⟩⟩

theorem batch {f : File} {img : Image} {r : Mapping} {rows : List (Entry × List Jump)}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (ok : rows.all (fun (e, js) => e.valid f && js.all (inspect f r e)) = true) :
    ∀ row ∈ rows, ∀ j ∈ row.2, Receipt f img row.1 j := by
  rintro ⟨e, js⟩ hr j hj
  obtain ⟨sym, all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hr)
  exact replay parsed valid seg sym (List.all_eq_true.mp all j hj)

end Jump

/-- A jump whose destination is a conditional branch, with the instruction
at each of the two outgoing addresses. Neither of those is executed. -/
structure Fork where
  jump : Jump
  taken : Slice
  fall : Slice

namespace Fork

def next (k : Fork) : Val :=
  BitVec.ofNat 64 k.jump.dst.pc + BitVec.ofNat 64 k.jump.dst.bytes.length

def check (k : Fork) : Bool :=
  k.jump.check && match decode k.jump.dst.bytes with
  | some (.user ⟨.jcc _ d, n⟩) =>
    n == k.jump.dst.bytes.length &&
    canonical (k.next + d) && (k.next + d).toNat == k.taken.pc &&
    canonical k.next && k.next.toNat == k.fall.pc &&
    (decode k.taken.bytes).isSome && (decode k.fall.bytes).isSome
  | _ => false

def inspect (f : File) (r : Mapping) (e : Entry) (k : Fork) : Bool :=
  k.check && windows f r e k.jump.code && windows f r e [k.taken, k.fall]

/-- The flags at the jump select the successor of the branch. The live CPU
reaches a complete instruction there, in unchanged text. -/
def Split (k : Fork) (g : Graph) (cc : Cc) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : State := (s.cpus i).arch
    s.memory = m → a.isa.rip.toNat = k.jump.src.pc → a.isa.stopped = false →
    ∃ t v, (machine p (fromBytes k.jump.code)).step s .tau t ∧
      (machine p (fromGraph g)).step s .tau t ∧
      (machine p (fromBytes k.jump.code)).step t .tau v ∧
      (machine p (fromGraph g)).step t .tau v ∧
      let c : State := (v.cpus i).arch
      let out := if cc.eval a.isa.flags then k.taken else k.fall
      c.isa.stopped = false ∧ c.isa.rip.toNat = out.pc ∧
      fetch v.memory c.isa.rip.toNat out.bytes.length = out.bytes ∧
      (decode out.bytes).isSome

theorem execute {k : Fork} {g : Graph} {cc : Cc} {d : Val} {m : PhysicalMemory}
    (pair : Jump.Pair k.jump g ⟨.jcc cc d, k.jump.dst.bytes.length⟩ m)
    (bound : Bound [k.taken, k.fall] m)
    (canon : canonical (k.next + d) = true) (target : (k.next + d).toNat = k.taken.pc)
    (through : k.next.toNat = k.fall.pc)
    (first : (decode k.taken.bytes).isSome) (second : (decode k.fall.bytes).isSome) :
    Split k g cc m := by
  intro p s i a mem rip live
  obtain ⟨t, v, one, oneG, two, twoG, pc, same, _, arch⟩ := pair p s i mem rip live
  refine ⟨t, v, one, oneG, two, twoG, ?_⟩
  dsimp only
  generalize hb : ((t.cpus i).arch : State) = b at pc same arch
  have alive : b.isa.stopped = false := by rw [same]; exact live
  have flags : b.isa.flags = a.isa.flags := by rw [same]; rfl
  have addr : b.isa.rip + BitVec.ofNat 64 k.jump.dst.bytes.length = k.next := by
    simp [next, ← pc]
  have text : v.memory = m := (text_preserved two).trans ((text_preserved one).trans mem)
  have lock : (Op.jcc cc d).lockIllegal = false := rfl
  have result : ((v.cpus i).arch : State).isa.stopped = false ∧
      ((v.cpus i).arch : State).isa.rip = if cc.eval a.isa.flags then k.next + d else k.next := by
    rw [arch]
    simp only [retire, X86.step, alive, lock, Bool.false_eq_true, ite_false, flags, addr]
    split
    · simp only [Cpu.setRipChecked, canon, ite_true]
      exact ⟨alive, trivial⟩
    · exact ⟨alive, rfl⟩
  refine ⟨result.1, ?_⟩
  rw [result.2, text]
  split
  · exact ⟨target, target ▸ bound k.taken (by simp), first⟩
  · exact ⟨through, through ▸ bound k.fall (by simp), second⟩

def Receipt (f : File) (img : Image) (e : Entry) (k : Fork) : Prop :=
  Jump.Receipt f img e k.jump ∧
  (∃ r : Mapping, r.ok f ∧ r.segment f true ∈ img.segments ∧ Within r e [k.taken, k.fall]) ∧
  ∃ g cc d, lift k.jump.code = some g ∧
    decode k.jump.dst.bytes = some (.user ⟨.jcc cc d, k.jump.dst.bytes.length⟩) ∧
    (k.next + d).toNat = k.taken.pc ∧ k.next.toNat = k.fall.pc ∧
    ∀ prior, let m := load img prior
      Bound [k.taken, k.fall] m ∧ Split k g cc m

theorem replay {f : File} {img : Image} {r : Mapping} {e : Entry} {k : Fork}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (sym : e.valid f = true) (pass : inspect f r e k = true) : Receipt f img e k := by
  simp only [inspect, Bool.and_eq_true] at pass
  obtain ⟨⟨ck, own⟩, out⟩ := pass
  unfold check at ck
  obtain ⟨jumpOk, ck⟩ := Bool.and_eq_true_iff.mp ck
  have base : Jump.Receipt f img e k.jump :=
    Jump.replay parsed valid seg sym (Bool.and_eq_true_iff.mpr ⟨jumpOk, own⟩)
  obtain ⟨within, bound⟩ := windows_sound parsed valid seg out
  split at ck <;> try contradiction
  next cc d n dest =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ck
    obtain ⟨⟨⟨⟨⟨⟨rfl, canon⟩, target⟩, _⟩, through⟩, first⟩, second⟩ := ck
    have ⟨_, _, _, g, j, u, lifted, _, _, dec, both⟩ := base
    obtain rfl : u = ⟨.jcc cc d, k.jump.dst.bytes.length⟩ := by
      rw [dest] at dec
      exact (Insn.user.inj (Option.some.inj dec)).symm
    exact ⟨base, ⟨r, valid, seg, within⟩, g, cc, d, lifted, dest, target, through,
      fun prior => ⟨bound prior, execute (both prior).2 (bound prior) canon target through
        first second⟩⟩

theorem batch {f : File} {img : Image} {r : Mapping} {rows : List (Entry × List Fork)}
    (parsed : parse f.bytes false = some img) (valid : r.ok f) (seg : r.segment f ∈ img.segments)
    (ok : rows.all (fun (e, ks) => e.valid f && ks.all (inspect f r e)) = true) :
    ∀ row ∈ rows, ∀ k ∈ row.2, Receipt f img row.1 k := by
  rintro ⟨e, ks⟩ hr k hk
  obtain ⟨sym, all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hr)
  exact replay parsed valid seg sym (List.all_eq_true.mp all k hk)

end Fork

end Solver.EndToEnd.LinkedExit
