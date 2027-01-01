import Solver.EndToEnd.TranslatedBlock
import Solver.Binary.MemLoop
import Solver.Isa.FaultMove
import Solver.Machine.Memory

/-! Forward repeated byte moves with separate effective translations for
the source and destination. Fixed tables, no interference and SC physical
RAM. Permission checks see the effective address, including stale hits.
The handler policy redirects the saved PC, without rolling back a prefix. -/
namespace Solver.EndToEnd.UserCopy
open Solver.Core Solver.Machine Solver.Machine.Arch.X86 Solver.Binary
open Solver.Binary.Artifact Solver.Machine.Image _root_.X86

structure Window where
  base : Nat
  table : PageTable
  cache : Machine.Tlb
  permit : VirtAddr → PhysAddr → Bool

def Window.va (w : Window) (j : Nat) := (w.base + j).toUInt64

def Window.resolve (w : Window) (j : Nat) : Option PhysAddr := do
  let v := w.va j
  let pa ← (MMU.translate w.table w.cache ⟨v⟩).1
  guard (w.permit v pa)
  return pa

/-- With fixed page tables, retaining fills gives the same effective accesses. -/
theorem filled (w : Window) (v : CpuVA) (j : Nat) :
    ({ w with cache := (MMU.translate w.table w.cache v).2 } : Window).resolve j =
      w.resolve j := by
  simp only [Window.resolve, Window.va, TranslatedBlock.fill_stable]
  rfl

structure Request where
  src : Window
  dst : Window

/-- Exclude wrap, repeated destinations and writes to future source bytes.
No contiguity or identity mapping is required. -/
structure Safe (q : Request) (n : Nat) : Prop where
  srcBound : q.src.base + n ≤ 2^64
  dstBound : q.dst.base + n ≤ 2^64
  apart : ∀ i j d, i < j → j < n → q.dst.resolve i = some d →
    q.src.resolve j ≠ some d ∧ q.dst.resolve j ≠ some d

theorem Safe.init {q : Request} {n : Nat} (h : Safe q (n+1)) : Safe q n :=
  ⟨Nat.le_trans (Nat.le_succ _) h.srcBound, Nat.le_trans (Nat.le_succ _) h.dstBound,
    fun i j d lt hi => h.apart i j d lt (Nat.lt_succ_of_lt hi)⟩

structure Result where
  ram : PhysicalMemory
  done : Nat
  fault : Option VirtAddr

def run (q : Request) (m : PhysicalMemory) : Nat → Result
  | 0 => ⟨m, 0, none⟩
  | n+1 =>
    let r := run q m n
    if r.fault.isSome then r else
    match q.src.resolve n, q.dst.resolve n with
    | none, _ => { r with fault := some (q.src.va n) }
    | _, none => { r with fault := some (q.dst.va n) }
    | some a, some b => ⟨Memory.put r.ram b (r.ram a), n+1, none⟩

def Denied (q : Request) (j : Nat) (v : VirtAddr) : Prop :=
  (q.src.resolve j = none ∧ v = q.src.va j) ∨
  ((q.src.resolve j).isSome ∧ q.dst.resolve j = none ∧ v = q.dst.va j)

structure Exact (q : Request) (m : PhysicalMemory) (n : Nat) (r : Result) : Prop where
  status : match r.fault with
    | none => r.done = n
    | some v => r.done < n ∧ Denied q r.done v
  copied : ∀ j < r.done, ∃ a b, q.src.resolve j = some a ∧ q.dst.resolve j = some b ∧
    r.ram b = m a
  frame : ∀ p, (∀ j < r.done, q.dst.resolve j ≠ some p) → r.ram p = m p

theorem Exact.bound {q m n r} (h : Exact q m n r) : r.done ≤ n := by
  have status := h.status
  cases e : r.fault <;> simp only [e] at status
  · exact Nat.le_of_eq status
  · exact Nat.le_of_lt status.1

theorem Exact.complete {q m n r} (h : Exact q m n r)
    (mapped : ∀ j < n, (q.src.resolve j).isSome ∧ (q.dst.resolve j).isSome) :
    r.fault = none ∧ r.done = n := by
  have st := h.status
  cases e : r.fault <;> simp only [e] at st
  · exact ⟨rfl, st⟩
  · obtain ⟨a, b⟩ := mapped _ st.1
    rcases st.2 with ⟨bad, _⟩ | ⟨_, bad, _⟩
    · simp [bad] at a
    · simp [bad] at b

theorem exact_copy (q : Request) (m : PhysicalMemory) (n : Nat) (safe : Safe q n) :
    Exact q m n (run q m n) := by
  induction n with
  | zero => exact ⟨rfl, by simp [run], fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨status, copied, frame⟩ := ih safe.init
    rw [run]
    cases e : (run q m n).fault with
    | some v =>
      simp only [e, Option.isSome_some, ↓reduceIte] at status ⊢
      refine ⟨?_, copied, frame⟩
      rw [e]
      exact ⟨Nat.lt_succ_of_lt status.1, status.2⟩
    | none =>
      simp only [e, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at status ⊢
      rw [status] at copied frame
      cases ha : q.src.resolve n with
      | none =>
        refine ⟨?_, ?_, ?_⟩ <;> simp only [status]
        · exact ⟨Nat.lt_succ_self n, Or.inl ⟨ha, rfl⟩⟩
        · exact copied
        · exact frame
      | some a =>
        cases hb : q.dst.resolve n with
        | none =>
          refine ⟨?_, ?_, ?_⟩ <;> simp only [status]
          · exact ⟨Nat.lt_succ_self n, Or.inr ⟨by simp [ha], hb, rfl⟩⟩
          · exact copied
          · exact frame
        | some b =>
          refine ⟨rfl, ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
            · obtain ⟨u, v, hu, hv, eq⟩ := copied j lt
              have ne : v ≠ b := by
                rintro rfl
                exact (safe.apart j n v lt (by omega) hv).2 hb
              exact ⟨u, v, hu, hv, by simp [Memory.put, ne, eq]⟩
            · exact ⟨a, b, ha, hb, by
                simp only [Memory.put, ↓reduceIte]
                exact frame a fun i hi h => (safe.apart i _ a hi (by omega) h).1 ha⟩
          · intro p outside
            have ne : p ≠ b := by rintro rfl; exact outside n (Nat.lt_succ_self _) hb
            simp only [Memory.put, ite_eq_right ne]
            exact frame p fun j hj => outside j (Nat.lt_succ_of_lt hj)

theorem physical {P : Platform} (s : Memory.State P .sc) (i : CpuId) (q : Request) (n : Nat) (safe : Safe q n) :
    ∃ tr, Steps (Memory.semantics P .sc) s tr { s with memory := (run q s.memory n).ram } ∧
      tr.length = 2 * (run q s.memory n).done := by
  induction n with
  | zero => exact ⟨[], .refl _, rfl⟩
  | succ n ih =>
    obtain ⟨tr, path, len⟩ := ih safe.init
    rw [run]
    split
    · exact ⟨tr, path, len⟩
    split
    · exact ⟨tr, path, len⟩
    · exact ⟨tr, path, len⟩
    next a b _ _ =>
      let t : Memory.State P .sc := { s with memory := (run q s.memory n).ram }
      have rd : (Memory.semantics P .sc).step t
          (.vis (.memRead i .normal a 1 (t.memory a).toUInt64 .none)) t :=
        .load (dom := .normal) (o := .none) (c := i) t trivial trivial a
      have wr : (Memory.semantics P .sc).step t
          (.vis (.memWrite i .normal b 1 (t.memory a).toUInt64 .none))
          (Memory.issue t i b (t.memory a)) :=
        .store (dom := .normal) (o := .none) (c := i) t trivial trivial b (t.memory a) (by simp)
      have st := (exact_copy q s.memory n safe.init).status
      have no : (run q s.memory n).fault = none := by simp_all
      simp only [no] at st
      exact ⟨_, path.trans (.step rd (.single wr)), by simp [len, st, Nat.mul_succ]⟩

/-- An iteration exposes exactly one source byte to the ISA. Its destination
write and restart registers must agree with the translated physical result. -/
def Iteration (i : CpuId) (op : Insn) (q : Request) (j n : Nat) (input output : UInt8) : Prop :=
  ∀ (a : State), a.isa.stopped = false → a.isa.flags.df = false →
    a.isa.regs.get .rsi = (q.src.va j).toBitVec →
    a.isa.regs.get .rdi = (q.dst.va j).toBitVec →
    a.isa.regs.get .rcx = BitVec.ofNat 64 (n-j) →
    a.isa.mem.read (q.src.va j).toBitVec = input.toBitVec →
    let b := (effect op i a).2
    b.isa.mem = a.isa.mem.write (q.dst.va j).toBitVec output.toBitVec ∧
    b.isa.rip = a.isa.rip ∧ b.isa.regs.get .rcx = BitVec.ofNat 64 (n-j) - 1 ∧
    b.isa.regs.get .rsi = (q.src.va j).toBitVec + 1 ∧
    b.isa.regs.get .rdi = (q.dst.va j).toBitVec + 1

abbrev move := Transfer.repOp .copy .b 2

theorem iteration (i : CpuId) (q : Request) (j n : Nat) (b : UInt8) (lt : j < n) (fit : n < 2^64) :
    Iteration i move q j n b b := by
  intro a live forward src dst count byte
  have nz : BitVec.ofNat 64 (n-j) ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt (show n-j < 2^64 by omega)] at this
    omega
  simp [effect, move, Transfer.repOp, Transfer.Kind.op, X86.step, live, show repApplies .rep .movs = true by rfl, Cpu.setRip,
    count, nz, RepPrefix.terminates, retire, stringIter, forward, src, dst,
    Cpu.writeMem, Cpu.readMem, Cpu.setReg, Value.writeView, Mem.writeSize, Mem.writeN,
    Mem.readSize, Mem.readN, Size.bytes, byte]

/-- PC-relative records with two signed 32-bit displacements and a policy word.
Each displacement is relative to its own field. -/
def relative (base : Nat) (bytes : List UInt8) : Int :=
  Int.ofNat base + (BitVec.ofNat 32 (Relocation.number bytes)).toInt

def lookup (slot pc kind : Nat) (bytes : List UInt8) : Option Nat := do
  guard (bytes.length == 12 && relative slot (bytes.take 4) == pc &&
    Relocation.number (bytes.drop 8) == kind)
  let target := relative (slot+4) ((bytes.drop 4).take 4)
  guard (0 ≤ target && target != pc && target < 2^64)
  return target.toNat

/-- The abstract handler consumes the actual top frame, only on a matching
fault PC. No claim about handler code or platform exception routing. -/
def fixup (pc target : Nat) (a : State) : Option State := do
  let f :: rest := a.frames | none
  guard (f.vector == 14 && f.rip.toNat == pc)
  return iretq a { f with rip := BitVec.ofNat 64 target } rest

def Recovery (pc target : Nat) (v : VirtAddr) : Prop :=
  ∀ (a : State) (f : Solver.Isa.FaultMove.Fault), a.isa.rip.toNat = pc →
    let b := pageFault a f.gate v f.code
    b.cr .cr2 = v.toBitVec ∧ b.mode = .kernel ∧ b.isa.rip = f.gate.target ∧
    ∃ c, fixup pc target b = some c ∧ c.isa.rip.toNat = target ∧
      c.frames = a.frames ∧ c.mode = a.mode ∧ c.isa.mem = a.isa.mem ∧
      c.isa.regs.get .rcx = a.isa.regs.get .rcx

theorem recovery (pc target : Nat) (bound : target < 2^64) (v : VirtAddr) :
    Recovery pc target v := by
  intro a f rip b
  obtain ⟨addr, mode, gate, _⟩ := fault_frame a f.gate v f.code
  refine ⟨addr, mode, gate, ?_⟩
  cases h : f.gate.mask <;>
    simp [b, pageFault, enter, h, cli, fixup, guard, rip, iretq, restore, Cpu.setFlags,
      Cpu.setRip, Cpu.setReg, Nat.mod_eq_of_lt bound]

structure Site where
  pc : Nat
  text : Nat
  slot : Nat
  record : Nat
  kind : Nat
  target : Nat
  table : Nat
  index : Nat
  offset : Nat

/-- Section names are discovery hints. Check the allocated PROGBITS
section and exact record position against the embedded section headers. -/
def recordAt (f : File) (s : Site) : Bool := Option.isSome do
  let sh ← f.field 40 8
  let stride ← f.field 58 2
  let count ← f.field 60 2
  guard (64 ≤ stride && sh + count * stride ≤ f.size && 0 < s.table && s.table < count)
  let sec := sh + s.table * stride
  guard (f.field (sec+4) 4 == some 1)
  let flags ← f.field (sec+8) 8
  let va ← f.field (sec+16) 8
  let off ← f.field (sec+24) 8
  let len ← f.field (sec+32) 8
  guard (flags.testBit 1 && off+len ≤ f.size && len % 12 == 0 && (s.index+1)*12 ≤ len &&
    va+s.index*12 == s.slot && off+s.index*12 == s.offset)
  return ()

def Protected (q : Request) (n base len : Nat) : Prop :=
  ∀ j < n, ∀ k < len, q.dst.resolve j ≠ some (base+k).toUInt64

theorem preserved {q : Request} {n : Nat} {m : PhysicalMemory} {r : Result}
    (ok : Exact q m n r) {base len : Nat} (prot : Protected q n base len) :
    fetch r.ram base len = fetch m base len := by
  have bound := ok.bound
  induction len generalizing base with
  | zero => rfl
  | succ len ih =>
    rw [fetch, fetch, ok.frame (UInt64.ofNat base) (fun j hj => prot j (by omega) 0 (by omega))]
    exact congrArg (_ :: ·) (ih fun j hj k hk => by
      rw [show base+1+k = base+(k+1) by omega]
      exact prot j hj (k+1) (by omega))

/-- Check the loaded instruction and the exception record again in the
post-copy RAM. The two ranges must not be writable through the destination.
Only the given handler policy is considered, not exception-table discovery. -/
def Verified (site : Site) (m : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : Memory.State p .sc) (i : CpuId) (q : Request) (n : Nat),
    s.memory = m → n < 2^64 → Safe q n →
    Protected q n site.text 2 → Protected q n site.record 12 →
    let r := run q m n
    Exact q m n r ∧
    (∃ tr, Steps (Memory.semantics p .sc) s tr { s with memory := r.ram } ∧
      tr.length = 2 * r.done) ∧
    (∃ op, decode (fetch r.ram site.text 2) = some op ∧
      ∀ j < r.done, ∃ a b, q.src.resolve j = some a ∧ q.dst.resolve j = some b ∧
        Iteration i op q j n (m a) (r.ram b)) ∧
    lookup site.slot site.pc site.kind (fetch r.ram site.record 12) = some site.target ∧
    ∀ v, r.fault = some v → Recovery site.pc site.target v

theorem verified {site : Site} {m : PhysicalMemory}
    (code : decode (fetch m site.text 2) = some move)
    (row : lookup site.slot site.pc site.kind (fetch m site.record 12) = some site.target)
    (fit : site.target < 2^64) : Verified site m := by
  intro p s i q n mem small safe text table r
  have ok := exact_copy q m n safe
  refine ⟨ok, ?_, ⟨move, by rw [preserved ok text, code], ?_⟩,
    by rw [preserved ok table, row], fun v _ => recovery _ _ fit v⟩
  · have path := physical s i q n safe
    rw [mem] at path
    exact path
  · intro j hj
    obtain ⟨a, b, ha, hb, byte⟩ := ok.copied j hj
    refine ⟨a, b, ha, hb, ?_⟩
    unfold r
    rw [byte]
    exact iteration i q j n _ (Nat.lt_of_lt_of_le hj ok.bound) small

open TranslatedBlock (Maps readText read_mapped)

/-- Both virtual and physical windows come from the same file offsets.
The table and instruction share an executable load segment in this replay. -/
def Receipt (f : File) (s : Site) : Prop :=
  recordAt f s = true ∧
  ∃ vi pi, parse f.bytes false = some vi ∧ parse f.bytes true = some pi ∧
    ∀ prior, let m := load pi prior
      decode (fetch m s.text 2) = some move ∧
      lookup s.slot s.pc s.kind (fetch m s.record 12) = some s.target ∧
      (∀ pt cache, Maps pt cache s.pc s.text 2 → ∃ last,
        readText pt m cache s.pc 2 = some ((fetch (load vi prior) s.pc 2).map UInt8.toBitVec, last)) ∧
      Verified s m

theorem replay {f : File} {vi pi : Image} {v r : Artifact.Mapping} {s : Site}
    (virt : parse f.bytes false = some vi) (phys : parse f.bytes true = some pi)
    (vv : v.ok f) (vm : v.segment f ∈ vi.segments)
    (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (position : recordAt f s = true)
    (bounds : v.base ≤ s.pc ∧ s.pc+2 ≤ v.base+v.len ∧
      r.base ≤ s.text ∧ s.text+2 ≤ r.base+r.len ∧
      v.base ≤ s.slot ∧ s.slot+12 ≤ v.base+v.len ∧
      r.base ≤ s.record ∧ s.record+12 ≤ r.base+r.len ∧
      v.off + (s.pc-v.base) = r.off + (s.text-r.base) ∧
      v.off + (s.slot-v.base) = r.off + (s.record-r.base) ∧
      v.off + (s.slot-v.base) = s.offset ∧
      v.base ≤ s.target ∧ s.target < v.base+v.len ∧ s.target < 2^64)
    (op : decode (f.slice (v.off + (s.pc-v.base)) 2) = some move)
    (entry : lookup s.slot s.pc s.kind (f.slice (v.off + (s.slot-v.base)) 12) = some s.target) :
    Receipt f s := by
  obtain ⟨vl, vh, pl, ph, _, _, rl, rh, code, record, _, _, _, fit⟩ := bounds
  refine ⟨position, vi, pi, virt, phys, fun prior => ?_⟩
  have loaded := load_loaded (parse_check phys) prior
  have a := fetch_slice pv pm loaded pl ph
  have b := fetch_slice pv pm loaded rl rh
  have c := fetch_slice vv vm (load_loaded (parse_check virt) prior) vl vh
  rw [← code] at a
  rw [← record] at b
  rw [← a] at op
  rw [← b] at entry
  refine ⟨op, entry, ?_, verified op entry fit⟩
  intro pt cache maps
  rw [c, ← a]
  exact read_mapped _ maps

end Solver.EndToEnd.UserCopy
