import Solver.Certificate.LinkedStep
import Solver.Isa.Jit.Elf
import Solver.Machine.Relocation
import EDSL.ELF.Format
import Solver.Binary.Move

/-! Straight-line x86-64 regions on a sequential instruction port. The
decoder consumes the actual fetch at RIP. There is no candidate table in
the transition relation. A RET ends the invocation, including a faulting
return. The data port is the ISA memory, independent of the code mapping. -/
namespace Solver.Certificate.LinkedLeaf
open Solver.Core Solver.Machine.Image X86

/-- A fall-through action carries exactly the side conditions required by
the scalar frame proof shared with the graph checker. -/
structure Scalar where
  dst : GPR
  body : LinkedFlow.Scalar
  legal : (body.op dst).lockIllegal = false
  valid : body.valid = true

def Scalar.op (i : Scalar) : Op := i.body.op i.dst

/-- Select the first complete instruction before asking whether it belongs
to the leaf fragment. In particular a store or branch ends the search. -/
private def first (bs : List UInt8) : Option (Solver.Binary.Insn × Nat) :=
  (List.range 15).findSome? fun k =>
    (Solver.Binary.decode (bs.take (k+1))).map (·, k+1)

/-- The outer option rejects unsupported instructions. The inner option
distinguishes a near return from scalar fall-through. -/
def decode (bs : List UInt8) : Option (Option Scalar × Nat) := do
  guard (bs.length == 15)
  let (.user ins, n) ← first bs | none
  if ins = ⟨.ret, n⟩ then return (none, n)
  let some (.plain d i) := LinkedFlow.classify ins.op | none
  if h : ins = ⟨i.op d, n⟩ ∧ (i.op d).lockIllegal = false ∧ i.valid = true then
    return (some ⟨d, i, h.2.1, h.2.2⟩, n)
  none

private theorem first_exact {bs : List UInt8} {i : Solver.Binary.Insn} {n : Nat}
    (ok : first bs = some (i, n)) :
    0 < n ∧ n ≤ 15 ∧ Solver.Binary.decode (bs.take n) = some i := by
  obtain ⟨pre, k, post, eq, hit, _⟩ := List.findSome?_eq_some_iff.mp ok
  have small := List.mem_range.mp (show k ∈ List.range 15 by simp [eq])
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hit
  obtain ⟨_, dec, rfl, rfl⟩ := hit
  exact ⟨by omega, small, dec⟩

/-- Every accepted fetch, including the final RET, has the same operation
and length in the exact-slice decoder. -/
theorem decode_exact {bs : List UInt8} {op : Option Scalar} {n : Nat}
    (ok : decode bs = some (op, n)) :
    0 < n ∧ n ≤ 15 ∧ Solver.Binary.decode (bs.take n) =
      some (.user ⟨op.elim Op.ret Scalar.op, n⟩) := by
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, ⟨ins, k⟩, hit, ok⟩ := ok
  obtain ⟨pos, small, exactSlice⟩ := first_exact hit
  cases ins with
  | trap => contradiction
  | user ins =>
    simp only [pure] at ok
    split at ok
    · next ret =>
      obtain ⟨rfl, rfl⟩ := ok
      rw [ret] at exactSlice
      exact ⟨pos, small, exactSlice⟩
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    next eq =>
      obtain ⟨rfl, rfl⟩ := ok
      rw [eq.1] at exactSlice
      exact ⟨pos, small, exactSlice⟩

theorem fallthrough (i : Scalar) (n : Nat) (a : Cpu) (live : a.stopped = false) :
    let t := X86.step ⟨i.op, n⟩ a
    t.mem = a.mem ∧ t.rip = a.rip + BitVec.ofNat 64 n ∧ t.stopped = false := by
  obtain ⟨mem, rip, alive, _⟩ := LinkedFlow.scalar_frame i.dst i.body n a live i.legal i.valid
  exact ⟨mem, rip, alive⟩

private theorem ret_mem (a : Cpu) (n : Nat) (live : a.stopped = false) :
    (X86.step ⟨.ret, n⟩ a).mem = a.mem := by
  simp [X86.step, live, Cpu.setReg, Cpu.halt]
  split <;> first | rfl | split <;> rfl

def platform : Platform :=
  ⟨.x86_64, .sequential, Cpu, Bool, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

abbrev State := MachineState platform

def cpu (s : State) : Cpu := (s.cpus 0).arch
def done (s : State) : Bool := (s.cpus 0).control

def retire (s : State) (a : Cpu) (last : Bool) : State :=
  { s with cpus := fun i => if i = 0 then { s.cpus 0 with arch := a, control := last }
                           else s.cpus i }

def issue (s : State) : Option State := do
  guard (!done s && !(cpu s).stopped)
  let (op, n) ← decode (fetch s.memory (cpu s).rip.toNat 15)
  let i := op.elim Op.ret Scalar.op
  return retire s (X86.step ⟨i, n⟩ (cpu s)) op.isNone

def machine : MachineSemantics platform := ⟨fun s l t => l = .tau ∧ issue s = some t⟩

/-- The final 14 bytes are lookahead only. The rank includes the RET. -/
def checkPath : Nat → List UInt8 → Bool
  | 0, _ => false
  | rank + 1, bs =>
    match decode (bs.take 15) with
    | none => false
    | some (none, n) => rank == 0 && bs.length == n + 14
    | some (some _, n) => decide (0 < n ∧ n < bs.length) && checkPath rank (bs.drop n)

def check (pc : Nat) (bs : List UInt8) (rank : Nat) : Bool :=
  decide (pc + bs.length ≤ 2^64) && checkPath rank bs

/-- A leaf step fetches exactly the instruction it executes at the current
RIP. The remaining lookahead is outside that instruction. -/
theorem issue_exact {s t : State} (ok : issue s = some t) :
    ∃ i : Instr, 0 < i.len ∧ i.len ≤ 15 ∧
      Solver.Binary.decode (fetch s.memory (cpu s).rip.toNat i.len) = some (.user i) ∧
      cpu t = X86.step i (cpu s) := by
  simp only [issue, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨_, _, ⟨op, n⟩, dec, rfl⟩ := ok
  obtain ⟨pos, len, same⟩ := decode_exact dec
  rw [fetch_take _ _ _ _ len] at same
  exact ⟨⟨op.elim Op.ret Scalar.op, n⟩, pos, len, same, by simp [cpu, retire]⟩

/-- A witness includes progress. A stuck decoder cannot certify a region. -/
inductive Path : State → Nat → Prop
  | exit {s} : done s = true → Path s 0
  | next {s t k} : issue s = some t → (cpu t).mem = (cpu s).mem →
      Path t k → Path s (k+1)

private theorem enough {bs : List UInt8} {i : Option Scalar × Nat}
    (h : decode (bs.take 15) = some i) : 15 ≤ bs.length := by
  by_cases short : 15 ≤ bs.length
  · exact short
  have ne : min 15 bs.length ≠ 15 := by omega
  simp [decode, guard, ne, failure] at h

theorem path {pc rank : Nat} {bs : List UInt8} {s : State}
    (ok : check pc bs rank = true) (start : done s = false)
    (live : (cpu s).stopped = false) (atPC : (cpu s).rip.toNat = pc)
    (bytes : fetch s.memory pc bs.length = bs) : Path s rank := by
  induction rank generalizing pc bs s with
  | zero => simp [check, checkPath] at ok
  | succ k ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, checkPath] at ok
    obtain ⟨limit, ok⟩ := ok
    cases h : decode (bs.take 15) with
    | none => simp [h] at ok
    | some pair =>
      obtain ⟨op, n⟩ := pair
      have port : fetch s.memory pc 15 = bs.take 15 := by
        rw [← fetch_take _ _ _ _ (enough h), bytes]
      have issued : issue s = some (retire s
          (X86.step ⟨op.elim Op.ret Scalar.op, n⟩ (cpu s)) op.isNone) := by
        simp [issue, guard, start, live, atPC, port, h]
      cases op with
      | none =>
        simp only [h, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨rfl, _⟩ := ok
        refine .next issued ?_ (.exit ?_)
        · simpa [cpu, retire] using ret_mem (cpu s) n live
        · simp [done, retire]
      | some i =>
        simp only [h, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨_, fit⟩, tail⟩ := ok
        let t := retire s (X86.step ⟨i.op, n⟩ (cpu s)) false
        have after : cpu t = X86.step ⟨i.op, n⟩ (cpu s) := by simp [t, cpu, retire]
        obtain ⟨same, rip, alive⟩ := fallthrough i n (cpu s) live
        refine Path.next (t := t) issued (after ▸ same) ?_
        apply ih (pc := pc+n) (bs := bs.drop n)
        · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.length_drop]
          exact ⟨by omega, tail⟩
        · simp [done, t, retire]
        · rwa [after]
        · have small : n < 2^64 := by omega
          rw [after, rip, BitVec.toNat_add, atPC, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]
        · rw [List.length_drop, ← fetch_drop, show t.memory = s.memory from rfl, bytes]

def preserved (s t : State) : Prop :=
  (cpu t).mem = (cpu s).mem ∧ t.memory = s.memory

private theorem code_frame {s t : State} (h : issue s = some t) : t.memory = s.memory := by
  simp only [issue, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, ⟨_, _⟩, _, h⟩ := h
  cases h
  rfl

private theorem Path.step {s t : State} {l : Label} {n : Nat}
    (h : Path s n) (edge : machine.step s l t) :
    preserved s t ∧ ∃ k, n = k+1 ∧ Path t k := by
  obtain ⟨_, run⟩ := edge
  cases h with
  | exit last => simp [issue, guard, last, failure] at run
  | next move same tail =>
    cases Option.some.inj (move.symm.trans run)
    exact ⟨⟨same, code_frame move⟩, _, rfl, tail⟩

/-- The effect graph of a straight-line region retains both memories.
A node is indexed by the number of instructions left to retire. -/
def graphPlatform : Platform := { platform with ArchState := Mem, ControlState := Nat }
abbrev Node := MachineState graphPlatform

def project (s : State) (n : Nat) : Node :=
  { cpus := fun _ => ⟨(cpu s).mem, n, (), ()⟩
    memory := s.memory, memorySys := (), devices := fun _ => (), irq := (), iommu := (), bus := () }

def credit (s : Node) : Nat := (s.cpus 0).control

def graph : MachineSemantics graphPlatform where
  step s l t := l = .tau ∧ credit s = credit t + 1 ∧
    (t.cpus 0).arch = (s.cpus 0).arch ∧ t.memory = s.memory

def simulation : ForwardSim machine graph some where
  rel s node := Path s (credit node) ∧ node = project s (credit node)
  sim := by
    rintro s l t node ⟨p, eq⟩ edge
    obtain ⟨mem, k, dec, next⟩ := p.step edge
    refine ⟨project t k, Steps.single (l := l) ?_, next, rfl⟩
    refine ⟨edge.1, dec, ?_, ?_⟩
    · rw [eq]; exact mem.1
    · rw [eq]; exact mem.2

theorem graph_trace {s t : Node} {tr : Trace} (run : Steps graph s tr t) :
    credit s = tr.length + credit t ∧
    (t.cpus 0).arch = (s.cpus 0).arch ∧ t.memory = s.memory := by
  induction run with
  | refl => simp
  | step edge _ ih =>
    obtain ⟨_, dec, mem, code⟩ := edge
    exact ⟨by rw [List.length_cons, dec, ih.1]; omega,
      ih.2.1.trans mem, ih.2.2.trans code⟩

private theorem Path.trace {s t : State} {tr : Trace} {n : Nat}
    (h : Path s n) (run : Steps machine s tr t) :
    preserved s t ∧ ∃ k, n = tr.length + k ∧ Path t k := by
  obtain ⟨node, steps, tail, eq⟩ :=
    Solver.Binary.replay_steps simulation run (s₂ := project s n) ⟨h, rfl⟩
  obtain ⟨dec, mem, code⟩ := graph_trace steps
  refine ⟨⟨?_, ?_⟩, credit node, dec, tail⟩
  · rw [eq] at mem; exact mem
  · rw [eq] at code; exact code

def contract (init : State) (rank : Nat) : Contract platform where
  pre s := done s = false ∧ (cpu s).stopped = false
  post s := preserved init s ∧ (done s = true ∨ ∃ t, issue s = some t)
  rely _ _ := True
  guarantee := preserved
  traceSafe tr := tr.length ≤ rank

def Verified (pc : Nat) (bs : List UInt8) (rank : Nat) : Prop :=
  ∀ s, done s = false → (cpu s).stopped = false → (cpu s).rip.toNat = pc →
    fetch s.memory pc bs.length = bs → ContractSatisfied machine s (contract s rank)

theorem verified {pc rank : Nat} {bs : List UInt8} (ok : check pc bs rank = true) :
    Verified pc bs rank := by
  intro s start live rip bytes
  have p := path ok start live rip bytes
  refine ⟨⟨start, live⟩, ?_, ?_, ?_⟩
  · rintro _ _ _ ⟨_, run⟩ edge
    obtain ⟨_, _, _, q⟩ := p.trace run
    exact (q.step edge).1
  · rintro _ ⟨_, run⟩
    obtain ⟨mem, _, _, q⟩ := p.trace run
    refine ⟨mem, ?_⟩
    cases q with
    | exit last => exact .inl last
    | next move _ _ => exact .inr ⟨_, move⟩
  · intro tr t run
    obtain ⟨_, _, len, _⟩ := p.trace run
    change tr.length ≤ rank
    omega

open Solver.Machine.Relocation

/-- File-backed executable bytes, interpreted at the runtime PC. -/
def text (img : Image) (a : Nat) : Bool :=
  Solver.Isa.Jit.Elf.backed img (BitVec.ofNat 64 a) 1

theorem fetch_loaded {pc : Nat} {bs : List UInt8} {img : Image} {fixes : List Fix}
    (layout : admissible img fixes = true) (clear : avoids (text img) fixes = true)
    (span : window img (text img) pc bs.length = some bs) (mem : PhysicalMemory) :
    fetch (load (patch img fixes) mem) pc bs.length = bs := by
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp layout).1).1
  have sealed := (load_loaded (patch_check ok fixes) mem).sealed (text img)
  have before : Sealed img (text img) (load (patch img fixes) mem) := by
    intro a b h
    exact sealed a b ((sealedByte_untouched layout (avoids_sound clear) a).trans h)
  exact before.fetch_eq span

theorem Verified.loaded {pc rank : Nat} {bs : List UInt8}
    (proof : Verified pc bs rank) {img : Image} {fixes : List Fix}
    (layout : admissible img fixes = true) (clear : avoids (text img) fixes = true)
    (span : window img (text img) pc bs.length = some bs)
    (s : State) (start : done s = false) (live : (cpu s).stopped = false)
    (rip : (cpu s).rip.toNat = pc) :
    let t := { s with memory := load (patch img fixes) s.memory }
    ContractSatisfied machine t (contract t rank) := by
  apply proof { s with memory := load (Solver.Machine.Relocation.patch img fixes) s.memory } start live rip
  exact fetch_loaded layout clear span s.memory

/-- Project the verified code window over arbitrary other memory. -/
def region (pc : Nat) (bs : List UInt8) : Image :=
  ⟨pc, [⟨pc, ⟨bs.toArray⟩, bs.length, false, true⟩]⟩

def Closed (pc : Nat) (bs : List UInt8) (rank : Nat) : Prop :=
  Verified pc bs rank ∧ ∀ s : State, done s = false → (cpu s).stopped = false →
    (cpu s).rip.toNat = pc →
    let t := { s with memory := load (region pc bs) s.memory }
    ContractSatisfied machine t (contract t rank)

def replay (pc : Nat) (bs : List UInt8) (rank : Nat) : Bool :=
  check pc bs rank && admissible (region pc bs) [] &&
  window (region pc bs) (text (region pc bs)) pc bs.length == some bs

theorem closed {pc rank : Nat} {bs : List UInt8} (ok : replay pc bs rank = true) :
    Closed pc bs rank := by
  simp only [replay, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨proof, layout⟩, span⟩ := ok
  refine ⟨verified proof, ?_⟩
  intro s start live rip
  have h := (verified proof).loaded layout (by rfl) span s start live rip
  exact h

end Solver.Certificate.LinkedLeaf

/-! ELF64 projection for a sequential x86-64 invocation. Relocation values
are immaterial to this property. Check the full write footprint, including
PLT slots, and quantify over the eight bytes written to each slot. -/
namespace Solver.Certificate.LinkedImage
open Solver.Machine.Image Solver.Machine.Relocation
open Solver.Certificate.LinkedLeaf

structure Slot where
  site : Nat
  kind : Nat

structure Layout where
  img : Image
  slots : List Slot

def Layout.fixes (l : Layout) (values : Nat → BitVec 64) : List Fix :=
  l.slots.map fun r => ⟨r.site, (Klean.Isa.bytesOf (values r.site)).map (fun b => UInt8.ofNat b.toNat)⟩

private def field (img : Image) (addr n : Nat) : Option Nat := do
  let g ← find img addr
  guard (addr + n ≤ g.base + g.data.size)
  le g.data (addr - g.base) n

private def records (img : Image) (bias table size : Nat) : Option (List Slot) := do
  guard (size % 24 == 0)
  if size == 0 then return []
  let g ← find img (bias + table)
  guard (bias + table + size ≤ g.base + g.data.size)
  (List.range (size / 24)).mapM fun i => do
    let a := bias + table + i * 24
    let dst ← field img a 8
    let info ← field img (a+8) 8
    let kind := info % 2^32
    guard (kind == 6 || kind == 7 || kind == 8)
    return ⟨bias + dst, kind⟩

private def dynamic (img : Image) (bias start size : Nat) : Option (List Slot) := do
  guard (size % 16 == 0)
  let mut tags : List (Nat × Nat) := []
  let mut terminated := false
  for i in [:size / 16] do
    let tag ← field img (start + 16*i) 8
    if tag == 0 then
      terminated := true
      break
    -- Reject REL, RELR, packed relocations and text relocations.
    guard (![17,18,19,22,35,36,37,0x6000000f,0x60000010,0x60000011,0x60000012,
      0x6fffe000,0x6fffe001,0x6fffe003].contains tag)
    let val ← field img (start + 16*i + 8) 8
    guard (tag != 30 || !val.testBit 2)
    if [7,8,9,2,20,23].contains tag then
      guard ((tags.lookup tag).isNone)
      tags := (tag, val) :: tags
  guard terminated
  let mut slots := []
  if (tags.lookup 7).isSome || (tags.lookup 8).isSome then
    guard (tags.lookup 9 == some 24)
    slots ← records img bias (← tags.lookup 7) (← tags.lookup 8)
  if (tags.lookup 23).isSome || (tags.lookup 2).isSome then
    guard (tags.lookup 20 == some 7)
    slots := slots ++ (← records img bias (← tags.lookup 23) (← tags.lookup 2))
  return slots

/-- Rebase PT_LOAD before reading virtual pointers from PT_DYNAMIC.
Section headers and proposed symbol sizes play no role in loading. -/
def layout (file : ByteArray) (bias : Nat) : Option Layout := do
  let raw ← parse file false
  guard (le file 18 2 == some 62 && le file 20 4 == some 1 && le file 6 1 == some 1)
  let kind ← le file 16 2
  guard ((kind == 2 && bias == 0) || kind == 3)
  guard (bias % EDSL.ELF.pageSize == 0)
  let img : Image := ⟨raw.entry + bias, raw.segments.map fun s => { s with base := s.base + bias }⟩
  guard (Solver.Machine.Image.check img)
  let off ← le file 32 8
  let stride ← le file 54 2
  let count ← le file 56 2
  let mut table := none
  for i in [:count] do
    let p := off + stride * i
    let tag ← le file p 4
    if tag == 1 then
      let align ← le file (p+48) 8
      let addr ← le file (p+16) 8
      let pos ← le file (p+8) 8
      guard (align ≤ 1 || (EDSL.ELF.powerOfTwo align && bias % align == 0 &&
        addr % align == pos % align))
    if tag == 2 then
      guard table.isNone
      table := some (bias + (← le file (p+16) 8), ← le file (p+32) 8)
  let slots ← match table with
    | none => some []
    | some (a, n) => dynamic img bias a n
  return ⟨img, slots⟩

def valid (l : Layout) (values : Nat → BitVec 64) : Bool :=
  admissible l.img (l.fixes values) && avoids (text l.img) (l.fixes values)

/-- Placement depends on relocation widths, never on the result of
symbol lookup. A zero-filled probe covers every possible resolution. -/
theorem valid_values (l : Layout) (x y : Nat → BitVec 64) : valid l x = valid l y := by
  have sep : apart (l.fixes x) = apart (l.fixes y) := by
    unfold Layout.fixes
    induction l.slots with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, apart, ih, List.all_map, Function.comp_def, Fix.disjoint,
        List.length_map, Klean.Isa.bytesOf_length]
  unfold valid admissible
  rw [sep]
  simp only [Layout.fixes, avoids, List.all_map, Function.comp_def, within, List.length_map,
    Klean.Isa.bytesOf_length]

def project (l : Layout) (pc n : Nat) : Option (List UInt8) :=
  window l.img (text l.img) pc n

theorem loaded {l : Layout} {pc rank : Nat} {bs : List UInt8}
    (values : Nat → BitVec 64) (ok : valid l (fun _ => 0) = true)
    (span : project l pc bs.length = some bs) (proof : Closed pc bs rank)
    (s : State) (start : done s = false) (live : (cpu s).stopped = false)
    (rip : (cpu s).rip.toNat = pc) :
    let t := { s with memory := load (patch l.img (l.fixes values)) s.memory }
    Solver.Core.ContractSatisfied machine t (contract t rank) := by
  rw [valid_values l _ values] at ok
  obtain ⟨layout, clear⟩ := Bool.and_eq_true_iff.mp ok
  exact proof.1.loaded layout clear span s start live rip

/-- Certificate for the exact executable window and its embedding in any
accepted ELF file with that projection, at the declared load bias. -/
def Verified (addr bias : Nat) (bs : List UInt8) (rank : Nat) : Prop :=
  Closed (addr + bias) bs rank ∧
  ∀ file l, layout file bias = some l → valid l (fun _ => 0) = true →
    project l (addr + bias) bs.length = some bs →
    ∀ (values : Nat → BitVec 64) (s : State), done s = false → (cpu s).stopped = false →
    (cpu s).rip.toNat = addr + bias →
    let t := { s with memory := load (patch l.img (l.fixes values)) s.memory }
    Solver.Core.ContractSatisfied machine t (contract t rank)

theorem verified {addr bias rank : Nat} {bs : List UInt8}
    (ok : replay (addr + bias) bs rank = true) : Verified addr bias bs rank :=
  ⟨closed ok, fun _ _ _ valid span values => loaded values valid span (closed ok)⟩

/-- Search is outside the proof. Stop at the first return and never
cross the supplied extent to find one. -/
def discover (l : Layout) (pc extent : Nat) : Option (Nat × List UInt8) := do
  let mut pos := pc
  for i in [:extent] do
    let (op, n) ← decode (← project l pos 15)
    pos := pos + n
    guard (pos ≤ pc + extent)
    if op.isNone then return (i+1, ← project l pc (pos - pc + 14))
  none

end Solver.Certificate.LinkedImage

/-! Lift forward and overlap-safe copies to rebased executable windows.
Both paths use the same installed image, with arbitrary relocation values. -/
namespace Solver.Certificate.LinkedCopy
open Solver.Core Solver.Machine.Arch.X86 Solver.Machine.Image
open Solver.Machine.Relocation (patch)
open Solver.Binary Solver.Binary.Transfer Overlap _root_.X86

/-- A dispatch includes the target's runtime address and complete body. -/
def code (pc : Nat) (xs : Chunks) : Option (Nat × Chunks) → List Slice
  | none => layout pc xs
  | some (target, ys) => layout pc xs ++ layout target ys

def Runs (pc : Nat) (slices : List Slice) (overlap : Bool) (mem : PhysicalMemory) : Prop :=
  ∀ (p : Platform) (s : MachineState (platform p)), s.memory = mem → ∀ i : CpuId,
    let a : State := (s.cpus i).arch
    a.isa.rip.toNat = pc → a.isa.stopped = false → a.isa.flags.df = false →
    (dst a).toNat + count a ≤ 2^64 → (src a).toNat + count a ≤ 2^64 →
    (overlap = false → (dst a).toNat ≤ (src a).toNat ∨ (src a).toNat + count a ≤ (dst a).toNat) →
    Protected a → canonical (saved a) = true →
    let n := if overlap then Move.cost a else Forward.cost (dst a).toNat (count a)
    ∃ t, Steps (machine p (fromBytes slices)) s (List.replicate n .tau) t ∧
      Forward.Returned a (t.cpus i).arch

def Verified (entry bias : Nat) (xs : Chunks) (jump : Option (Nat × Chunks)) : Prop :=
  let slices := code (entry + bias) xs jump
  let runs := Runs (entry + bias) slices jump.isSome
  (∀ m, Bound slices m → runs m) ∧
  ∀ file l, LinkedImage.layout file bias = some l → LinkedImage.valid l (fun _ => 0) = true →
    (∀ s ∈ slices, LinkedImage.project l s.pc s.bytes.length = some s.bytes) →
    ∀ values before, runs (load (patch l.img (l.fixes values)) before)

private theorem installed {entry bias xs jump}
    (run : ∀ m, Bound (code (entry + bias) xs jump) m →
      Runs (entry + bias) (code (entry + bias) xs jump) jump.isSome m) :
    Verified entry bias xs jump := by
  refine ⟨run, ?_⟩
  intro file l _ valid span values before
  rw [LinkedImage.valid_values l _ values] at valid
  obtain ⟨ok, clear⟩ := Bool.and_eq_true_iff.mp valid
  exact run _ fun s h => LinkedLeaf.fetch_loaded ok clear (span s h) before

theorem forward {entry bias : Nat} {xs : Chunks} (f : Forward.Layout)
    (decoded : lift (layout (entry + bias) xs) = some (f.graph (Forward.addr (entry + bias))))
    (valid : f.valid (Forward.addr (entry + bias)) = true) :
    Verified entry bias xs none := by
  apply installed
  intro m bound p s mem i a start live df fitsD fitsS order slot canon
  have rip : a.isa.rip = Forward.addr (entry + bias) := by simp [Forward.addr, ← start]
  obtain ⟨z, path, result⟩ := Forward.execute (g := f.graph (Forward.addr (entry + bias))) f i a
    (by rw [rip]; exact List.Subset.refl _) (by rwa [rip]) live df
    ⟨fitsD, fun _ => ⟨fitsS, order rfl⟩⟩ slot canon
  obtain ⟨t, run, eq⟩ := path.steps decoded s (mem.symm ▸ bound) rfl
  exact ⟨t, run, eq.symm ▸ result⟩

theorem move {entry bias target : Nat} {xs ys : Chunks} (l : Overlap.Layout) (f : Forward.Layout)
    (dispatch : lift (layout (entry + bias) xs) = some (chain (Forward.addr (entry + bias)) l.ops))
    (copy : lift (layout target ys) = some (f.graph (Forward.addr target)))
    (valid : f.valid (Forward.addr target) = true)
    (edge : l.target (Forward.addr (entry + bias)) = Forward.addr target)
    (canonPC : canonical (Forward.addr target) = true) :
    Verified entry bias xs (some (target, ys)) := by
  let g := chain (Forward.addr (entry + bias)) l.ops ++ f.graph (Forward.addr target)
  have decoded : lift (code (entry + bias) xs (some (target, ys))) = some g := by
    unfold lift at *
    rw [code, List.mapM_append, dispatch, copy]
    rfl
  apply installed
  intro m bound p s mem i a start live df fitsD fitsS _ slot canon
  have rip : a.isa.rip = Forward.addr (entry + bias) := by simp [Forward.addr, ← start]
  obtain ⟨z, path, result⟩ := Move.execute (g := g) l f i a
    (by rw [rip]; exact List.subset_append_left _ _)
    (by rw [rip, edge]; exact List.subset_append_right _ _)
    (by rwa [rip, edge]) (by rwa [rip, edge]) live df fitsD fitsS slot canon
  obtain ⟨t, run, eq⟩ := path.steps decoded s (mem.symm ▸ bound) rfl
  exact ⟨t, run, eq.symm ▸ result⟩

/-- Search at function entries only. Never read an instruction beyond
the proposed extent. The proof independently checks the complete graph. -/
def discover (l : LinkedImage.Layout) (width : Nat → Nat) (start extent : Nat) :
    Option (Chunks × (Forward.Layout ⊕ Overlap.Layout)) := do
  let mut pc := start
  let mut chunks := #[]
  for i in [:18] do
    let n := width pc
    guard (0 < n && n ≤ 15 && pc + n ≤ start + extent)
    let bs ← LinkedImage.project l pc n
    if i == 0 then
      let .user ⟨.mov .q (.reg .rax false) (.reg .rdi false), _⟩ ← decode bs | none
    chunks := chunks.push bs
    pc := pc + n
    if chunks.size == 12 then
      if let some j := Overlap.propose start chunks.toList then
        guard (canonical (j.target (Forward.addr start)))
        return (chunks.toList, .inr j)
  return (chunks.toList, .inl (← Forward.propose start chunks.toList))

end Solver.Certificate.LinkedCopy
