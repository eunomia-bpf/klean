import Solver.Core.Separation
import Solver.Flow.StepBound
import Solver.CallGraph.Budget
import Solver.CallGraph.Relocation

/-! Field dispatch over a growing collection of installations. The input
effects and the proposed writer list are separate. Unknown addresses may
overlap every field. A partial overwrite cannot install a pointer. -/
namespace Solver.CallGraph
open Solver.Core

structure FieldId where
  record : String
  offset : Nat
  deriving DecidableEq, Repr

namespace Field

inductive Origin where
  | relocation | initializer | store | memcpy | cast | assembly | external
  deriving DecidableEq, Repr

structure Write (T : Type) where
  origin : Origin
  site : Nat
  location : Option FieldId
  width : Nat
  value : Option T

structure World (T : Type) where
  effects : List (Write T)
  writers : List (Write T)

variable {T S : Type}

def Write.touches (f : FieldId) (width : Nat) (e : Write T) : Bool :=
  match e.location with
  | none => true
  | some g => decide (f.record = g.record ∧ g.offset < f.offset + width ∧
      f.offset < g.offset + e.width)

def World.link (w d : World T) : World T :=
  ⟨w.effects ++ d.effects, w.writers ++ d.writers⟩

def Future (w v : World T) : Prop := ∀ e ∈ w.effects, e ∈ v.effects

end Field
open Field

/-- The invocation relation may consult the future world, e.g. for
reentrant dispatch. Observations include arbitrary unfinished prefixes. -/
structure FieldContract (f : FieldId) (T S : Type) where
  width : Nat
  ready : T → Prop
  invoke : World T → T → S → S → Nat → (Nat → Prop) → Prop
  pre : S → Prop
  post : S → S → Prop
  stepBound : Nat
  footprint : Nat → Prop
  balance : S → S → Prop

namespace Field
variable {f : FieldId} {T S : Type} {k : FieldContract f T S}
  {w v d : World T} {t : T}

def Satisfies (k : FieldContract f T S) (w : World T) (t : T) : Prop :=
  k.ready t ∧ ∀ v, Future w v → ∀ a b n writes,
    k.pre a → k.invoke v t a b n writes →
    k.post a b ∧ n ≤ k.stepBound ∧ (∀ i, writes i → k.footprint i) ∧ k.balance a b

theorem Satisfies.mono (h : Satisfies k w t) (later : Future w v) : Satisfies k v t :=
  ⟨h.1, fun u next => h.2 u fun e he => next e (later e he)⟩

def Installs (k : FieldContract f T S) (w : World T) (e : Write T) : Prop :=
  e.location = some f ∧ e.width = k.width ∧
    ∃ x, e.value = some x ∧ Satisfies k w x

/-- Exact projection retains multiplicity and provenance, including
overlapping byte writes and escapes. A null or torn pointer is rejected. -/
structure WorldInv (k : FieldContract f T S) (w : World T) : Prop where
  positive : 0 < k.width
  coverage : w.effects.filter (Write.touches f k.width) = w.writers
  valid : ∀ e ∈ w.writers, Installs k w e

/-- Only the delta needs new proofs. Non-field effects must miss the
protected byte range, even if the write starts before the slot. -/
structure WorldExtension (k : FieldContract f T S) (w d : World T) : Prop where
  frame : d.effects.filter (Write.touches f k.width) = d.writers
  installs : ∀ e ∈ d.writers, Installs k (w.link d) e

theorem WorldExtension.preserve (h : WorldExtension k w d) (base : WorldInv k w) :
    WorldInv k (w.link d) := by
  refine ⟨base.positive, ?_, ?_⟩
  · simp only [World.link, List.filter_append, base.coverage, h.frame]
  intro e mem
  rcases List.mem_append.mp mem with old | new
  · obtain ⟨loc, width, x, hit, sat⟩ := base.valid e old
    exact ⟨loc, width, x, hit, sat.mono fun _ he => List.mem_append_left _ he⟩
  exact h.installs e new

/-- Origin of a changed observation, independent of the proposed list.
The binding below must cover all machine transitions, even silent ones. -/
def Produced (k : FieldContract f T S) (w : World T) (t : T) : Prop :=
  ∃ e ∈ w.effects, e.touches f k.width = true ∧ e.value = some t

theorem WorldInv.produced (h : WorldInv k w) (hit : Produced k w t) : Satisfies k w t := by
  obtain ⟨e, mem, touch, val⟩ := hit
  have writer : e ∈ w.writers := h.coverage ▸ List.mem_filter.mpr ⟨mem, touch⟩
  obtain ⟨_, _, x, same, sat⟩ := h.valid e writer
  cases Option.some.inj (same.symm.trans val)
  exact sat

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}
  {read : MachineState P → Nat → FieldId → Option T}

/-- Slot numbers identify receiver instances. A saved register can be
bound at the earlier reachable load. Disappearance is allowed, but every
subsequent non-null publication needs new evidence. -/
structure Binding (k : FieldContract f T S) (w : World T) (M : MachineSemantics P)
    (init : MachineState P) (read : MachineState P → Nat → FieldId → Option T) : Prop where
  start : ∀ i x, read init i f = some x → Produced k w x
  step : ∀ s l u, Reachable M init s → M.step s l u → ∀ i x, read u i f = some x →
    read s i f = some x ∨ Produced k w x

theorem writer_coverage (inv : WorldInv k w) (binding : Binding k w M init read)
    {s i g} (reach : Reachable M init s) (field : g = f)
    (load : read s i g = some t) : Satisfies k w t := by
  subst g
  have all : ∀ u, Reachable M init u → Reachable M init u ∧
      (read u i f = some t → Satisfies k w t) := by
    apply Reachable.invariant_induction
    · exact ⟨.refl _, fun h => inv.produced (binding.start i t h)⟩
    · rintro a l b ⟨hr, ih⟩ step
      exact ⟨hr.step step, fun h => (binding.step a l b hr step i t h).elim ih inv.produced⟩
  exact (all s reach).2 load

/-- A call site proves its continuation once from the field specification.
Linking never revisits the old implementations or enumerates targets. -/
theorem WorldExtension.dispatch (ext : WorldExtension k w d) (base : WorldInv k w)
    (binding : Binding k (w.link d) M init read) {s i g}
    (reach : Reachable M init s) (field : g = f) (load : read s i g = some t)
    {goal : Prop} (site : ∀ v x, Satisfies k v x → goal) : goal :=
  site _ _ (writer_coverage (ext.preserve base) binding reach field load)

namespace SSA
open Solver.Machine Klean.Llvm Klean.Llvm.Effect Klean.Llvm.Effect.Hardware
open Solver.EndToEnd.SSA

/-- An implementation includes its own immutable code and import bindings.
New modules do not have to fit into the old graph's index space. -/
structure Target where
  code : Budget.Code
  index : Nat

def Enters (x : Target) (args : List Word) (rt : Rt) (pc : Control) : Prop :=
  ∃ b, x.code.lookup x.index = some b ∧ enter b.fn args rt = some pc

/-- Observe every counted prefix, and the memory and label frame at every
reachable selected transition. No assumption of return or finite runs. -/
inductive Observe (x : Target) : Nat → (Nat → Prop) → Prop where
  | steps {p : Platform} {d : DeviceSpec} {bind : Hardware.Binding} {c : CpuId}
      {s t : ReadOnly.State p d} {args rt pc tr n}
      (entry : Enters x args rt pc)
      (path : InstSteps (Budget.counted x.code bind c)
        (ReadOnly.switch s c ⟨x.index, []⟩ pc, 0) tr (t, n)) :
      Observe x n (fun _ => False)
  | frame {p : Platform} {d : DeviceSpec} {bind : Hardware.Binding} {c : CpuId}
      {s u t : ReadOnly.State p d} {args rt pc l}
      (entry : Enters x args rt pc)
      (reach : Reachable (ReadOnly.machine x.code.image p d bind c)
        (ReadOnly.switch s c ⟨x.index, []⟩ pc) u)
      (step : selected (p := ReadOnly.stacked p) (d := d) bind c u l t ∨
        ReadOnly.Transfer x.code.image c u l t) :
      Observe x 0 (fun _ => ¬ ReadOnly.preserved u l t)

def spec (f : FieldId) (limit : Nat) : FieldContract f Target Unit where
  width := 8
  ready x := ∀ args rt, ∃ pc, Enters x args rt pc
  invoke _ x _ _ := Observe x
  pre _ := True
  post _ _ := True
  stepBound := limit
  footprint _ := False
  balance _ _ := True

variable {code : Budget.Code} {j limit : Nat} {world : World Target}

theorem verified (steps : Budget.Verified code) (quiet : ReadOnly.Verified code.image)
    {b} (found : code.lookup j = some b) (le : b.limit ≤ limit) :
    Satisfies (spec f limit) world ⟨code, j⟩ := by
  refine ⟨fun args rt => ?_, ?_⟩
  · obtain ⟨pc, ent, _⟩ := steps _ _ found args rt
    exact ⟨pc, b, found, ent⟩
  intro _ _ _ _ n writes _ run
  change Observe _ n writes at run
  cases run with
  | steps entry path =>
    obtain ⟨b', hit, eq⟩ := entry
    cases Option.some.inj (hit.symm.trans found)
    obtain ⟨pc, ent, sat⟩ := steps _ _ found _ _
    cases Option.some.inj (ent.symm.trans eq)
    exact ⟨trivial, Nat.le_trans (Budget.bound (sat _ _ _ _ _) path) le,
      fun _ h => h, trivial⟩
  | frame entry reach step =>
    obtain ⟨b', hit, eq⟩ := entry
    cases Option.some.inj (hit.symm.trans found)
    have lookup : code.image.lookup j = some b.toBody := by
      rw [Budget.Code.lookup_image, found]; rfl
    obtain ⟨pc, ent, sat⟩ := quiet _ _ lookup _ _ _ _ _ _ _
    cases Option.some.inj (ent.symm.trans eq)
    exact ⟨trivial, Nat.zero_le _, fun _ bad => bad (sat.reachPost _ reach _ _ step), trivial⟩

open Solver.Binary.Artifact

/-- The writable part of an ELF image is interpreted at link addresses.
The runtime binding must account for aliases, remapping and device writes. -/
def writable (img : File) (i : Nat) : Option (Nat × Nat) := do
  let start ← img.field 32 8
  let stride ← img.field 54 2
  let h := start + i * stride
  guard (img.field h 4 == some 1)
  let flags ← img.field (h+4) 4
  guard (flags.testBit 1)
  return (← img.field (h+16) 8, ← img.field (h+40) 8)

def protectedSlot (img : File) (slot : Nat) : Bool :=
  (img.field 56 2).any fun n => (List.range n).all fun i =>
    match writable img i with
    | none => true
    | some (base, size) => decide (slot + 8 ≤ base ∨ base + size ≤ slot)

/-- Arbitrary byte effects, including raw copies, casts and assembly.
Only the destination range matters, never the opcode or source type. -/
def CanWrite (img : File) (addr len : Nat) : Prop :=
  ∃ n i base size, img.field 56 2 = some n ∧ i < n ∧
    writable img i = some (base, size) ∧ base ≤ addr ∧ addr + len ≤ base + size

theorem disjoint {img : File} {slot addr len : Nat}
    (sealed : protectedSlot img slot = true) (access : CanWrite img addr len) :
    slot + 8 ≤ addr ∨ addr + len ≤ slot := by
  obtain ⟨n, i, base, size, count, hi, found, _, _⟩ := access
  simp only [protectedSlot, count, Option.any_some] at sealed
  have h := List.all_eq_true.mp sealed i (List.mem_range.mpr hi)
  simp only [found, decide_eq_true_eq] at h
  omega

/-- Each receipt has a single checked installation, separate from caller
evidence. The relative position is bound by the relocation itself. -/
def installation (f : FieldId) (code : Budget.Code) (e : Relocation.Entry) : Write Target :=
  ⟨.relocation, e.fileOffset, some ⟨f.record, e.offset⟩, 8, some ⟨code, e.implementation⟩⟩

def matchesEntry (f : FieldId) (limit : Nat) (code : Budget.Code) (img : File)
    (e : Relocation.Entry) : Bool :=
  e.offset == f.offset && protectedSlot img (e.linkedTable.value + e.offset) &&
    (code.lookup e.implementation).any fun b =>
      b.fn.name.toUTF8.data.toList == e.name && decide (b.limit ≤ limit)

structure Bound (obj img : File) (f : FieldId) (limit : Nat) (code : Budget.Code)
    (es : List Relocation.Entry) (w : World Target) : Prop where
  receipts : es.all (Relocation.Entry.check obj img) = true
  source : w.effects = es.map (installation f code)
  inv : WorldInv (spec f limit) w
  apart : ∀ e ∈ es, ∀ a n, CanWrite img a n →
    e.linkedTable.value + e.offset + 8 ≤ a ∨ a + n ≤ e.linkedTable.value + e.offset

theorem bound {obj img : File} {es : List Relocation.Entry}
    (steps : Budget.Verified code) (quiet : ReadOnly.Verified code.image)
    (receipts : es.all (Relocation.Entry.check obj img) = true)
    (ok : es.all (matchesEntry f limit code img) = true)
    (source : world.effects = es.map (installation f code))
    (coverage : world.effects.filter (Write.touches f 8) = world.writers) :
    Bound obj img f limit code es world := by
  have each := List.all_eq_true.mp ok
  refine ⟨receipts, source, ⟨Nat.zero_lt_succ _, coverage, ?_⟩, ?_⟩
  · intro e he
    rw [← coverage, source] at he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    have h := each r hr
    simp only [matchesEntry, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨off, _⟩, b, hit, _, le⟩ := h
    exact ⟨by simp [installation, off], rfl, _, rfl, verified steps quiet hit le⟩
  · intro e he a n access
    exact disjoint (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (each e he)).1).2 access

/-- Reduce the dynamic writer obligation to a physical range condition.
Every changed slot must be explained, including changes caused by opaque
instructions. An installation into a new receiver needs a delta receipt. -/
theorem Bound.binding {obj img es} (h : Bound obj img f limit code es world)
    {d : World Target} {read : MachineState P → Nat → FieldId → Option Target}
    (initial : ∀ i x, read init i f = some x →
      ∃ e ∈ es, (installation f code e).touches f 8 = true ∧
        (installation f code e).value = some x)
    (effect : ∀ s l u, Reachable M init s → M.step s l u → ∀ i x, read u i f = some x →
      read s i f = some x ∨ Produced (spec f limit) d x ∨
      ∃ e ∈ es, ∃ a n, CanWrite img a n ∧ a < e.linkedTable.value + e.offset + 8 ∧
        e.linkedTable.value + e.offset < a + n) :
    Field.Binding (spec f limit) (world.link d) M init read := by
  constructor
  · intro i x hit
    obtain ⟨e, mem, touch, val⟩ := initial i x hit
    exact ⟨_, List.mem_append_left _ (h.source.symm ▸ List.mem_map_of_mem mem), touch, val⟩
  intro s l u hr step i x hit
  rcases effect s l u hr step i x hit with same | ⟨e, mem, touch, val⟩ |
      ⟨e, mem, a, n, access, left, right⟩
  · exact .inl same
  · exact .inr ⟨e, List.mem_append_right _ mem, touch, val⟩
  exact False.elim ((h.apart e mem a n access).elim (Nat.not_le.mpr left) (Nat.not_le.mpr right))

private def elf64X86 (file : File) : Bool :=
  file.slice 0 7 == [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] && file.field 18 2 == some 62

/-- Check a module's undefined symbol, absolute relocation, immutable
table and corresponding linked definition. Resolution at load time and
the runtime protection of the relocated section remain explicit. -/
def imported (obj img : File) (e : Relocation.Entry) : Bool := Option.isSome do
  guard (elf64X86 img && (img.field 16 2 == some 2 || img.field 16 2 == some 3))
  guard (elf64X86 obj && obj.field 16 2 == some 1 && e.unique obj)
  let sh ← obj.field 40 8
  let stride ← obj.field 58 2
  let total ← obj.field 60 2
  let rela := sh + stride * e.rela
  let sec ← obj.field (rela+44) 4
  let tab := e.inputTable.table
  let header := sh + stride * sec
  guard (sec < total && tab == e.inputCode.table && obj.field (rela+40) 4 == some tab &&
    obj.field (rela+56) 8 == some 24 && obj.field (header+4) 4 == some 1 &&
    obj.field (header+8) 8 == some 2 && obj.field (header+16) 8 == some 0)
  let start ← obj.field (rela+24) 8
  let size ← obj.field (rela+32) 8
  let r := start + 24 * e.index
  let data ← obj.field (header+24) 8
  let span ← obj.field (header+32) 8
  guard (data + span ≤ obj.size && e.inputTable.value + e.inputTable.size ≤ span)
  guard (0 < e.inputCode.slot && e.fileOffset == data + e.inputTable.value + e.offset &&
    e.fileOffset + 8 ≤ obj.size && (e.index+1)*24 ≤ size && e.offset + 8 ≤ e.inputTable.size &&
    obj.field r 8 == some (e.inputTable.value + e.offset) &&
    obj.field (r+8) 8 == some (e.inputCode.slot * 2^32 + 1) &&
    obj.field (r+16) 8 == some 0)
  guard (obj.symbol tab e.inputTable.slot e.inputTable.value e.inputTable.size false
    (some e.tableName))
  let syms := sh + stride * tab
  let symbols ← obj.field (syms+24) 8
  let bytes ← obj.field (syms+32) 8
  guard (obj.field (symbols + 24*e.inputTable.slot + 6) 2 == some sec &&
    (e.inputCode.slot+1)*24 ≤ bytes)
  let sym := symbols + 24*e.inputCode.slot
  let strings ← obj.field (syms+40) 4
  let names ← obj.field (sh + stride*strings + 24) 8
  let n ← obj.field (sh + stride*strings + 32) 8
  let pos ← obj.field sym 4
  guard (obj.field (sym+6) 2 == some 0 && obj.field (sym+4) 1 == some 16 &&
    pos + e.name.length < n && obj.slice (names+pos) (e.name.length+1) == e.name ++ [0])
  guard (img.symbol e.linkedCode.table e.linkedCode.slot e.linkedCode.value
    e.linkedCode.size true (some e.name))
  return ()

def moduleDelta (f : FieldId) (code : Budget.Code) (e : Relocation.Entry) : World Target :=
  let event := installation f code e
  ⟨[event], [event]⟩

theorem importExtension {obj img : File} {e : Relocation.Entry}
    (steps : Budget.Verified code) (quiet : ReadOnly.Verified code.image)
    (receipt : imported obj img e = true)
    (ok : (e.offset == f.offset && (code.lookup e.implementation).any fun b =>
      b.fn.name.toUTF8.data.toList == e.name && decide (b.limit ≤ limit)) = true) :
    imported obj img e = true ∧
    WorldExtension (spec f limit) world (moduleDelta f code e) := by
  simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at ok
  obtain ⟨off, b, hit, _, le⟩ := ok
  refine ⟨receipt, ⟨?_, ?_⟩⟩
  · simp [moduleDelta, installation, Write.touches, spec, off]
  intro event mem
  have eq : event = installation f code e := List.mem_singleton.mp mem
  subst event
  exact ⟨by simp [installation, off], rfl, _, rfl, verified steps quiet hit le⟩

/-- Any indirect load with checked SSA provenance at the same field
inherits the guarantee for all future links. -/
def SiteSafe (k : FieldContract f Target Unit) (w : World Target)
    (g : FieldId) (fn : Fn) (sites : List Solver.CallGraph.Site) (siteCount ordinal : Nat) : Prop :=
  Relocation.readsField fn sites ordinal g.offset false (some siteCount) = true ∧ g = f ∧
  ∀ d, WorldExtension k w d → ∀ (P : Platform) (M : MachineSemantics P) init read,
    Binding k (w.link d) M init read → ∀ s i x, Reachable M init s →
    read s i g = some x → Satisfies k (w.link d) x

theorem siteSafe {g fn sites siteCount ordinal} (base : WorldInv (spec f limit) world)
    (load : Relocation.readsField fn sites ordinal g.offset false (some siteCount) = true) (same : g = f) :
    SiteSafe (spec f limit) world g fn sites siteCount ordinal :=
  ⟨load, same, fun _ ext _ _ _ _ binding _ _ _ reach hit =>
    writer_coverage (ext.preserve base) binding reach same hit⟩

end SSA

open Solver.Core.ByteEffects

/-- A peer can change arbitrary bytes outside the observed region. A later
link may also introduce new writers, subject to the same contract. -/
theorem WorldInv.peer {m m' : PhysicalMemory} {frame writes : Region}
    {observe : PhysicalMemory → Option T} (inv : WorldInv k w)
    (locality : Separation.Local frame observe) (apart : Separation.Disjoint writes frame)
    (effect : WritesWithin writes m m') (loaded : observe m = some t)
    (origin : Produced k w t) (ext : WorldExtension k w d) :
    WorldInv k (w.link d) ∧ observe m' = some t ∧ Satisfies k (w.link d) t :=
  ⟨ext.preserve inv, (Separation.disjoint_read locality apart effect).trans loaded,
   (inv.produced origin).mono fun _ h => List.mem_append_left _ h⟩

namespace Runtime
open Relocation Solver.Binary.Artifact Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Solver.EndToEnd
open Solver.EndToEnd.SSA

/-- Count all prefixes in the returning invocation semantics. Store names
range over the entire import closure. The caller chooses the naming map. -/
inductive Observe (img : ReadOnly.Image) (name : String → Nat) (j : Nat) :
    Nat → (Nat → Prop) → Prop
  | prefixRun {p : Platform} {d : DeviceSpec} {b : Hardware.Binding} {c : CpuId}
      {s t : Hardware.System p d} {args rt tr n body}
      (found : img.lookup j = some body)
      (entry : enter body.fn args rt = some (s.cpus c).control)
      (path : InstSteps (StepBound.countedReturning p d b c) (s, 0) tr (t, n)) :
      Observe img name j n (fun _ => False)
  | store {ty ptr} (hit : Footprint.Store img j ty ptr) :
      Observe img name j 0 (fun i => ∃ sym, ptr = .glob sym ∧ name sym = i)

def spec (f : FieldId) (g : Graph) (img : ReadOnly.Image) (fp : Footprint.Spec)
    (name : String → Nat) (limit : Nat) : FieldContract f Nat Unit where
  width := 8
  ready j :=
    (∃ b, img.lookup j = some b ∧ ∀ args rt, ∃ pc, enter b.fn args rt = some pc) ∧
    Footprint.Confined img j fp ∧ ∀ event, Footprint.Emits g img j event →
      (∃ n ∈ fp.globals, event = .store n) ∨ (∃ text ∈ fp.templates, event = .assembly text)
  invoke _ j _ _ := Observe img name j
  pre _ := True
  post _ _ := True
  stepBound := limit
  footprint i := ∃ sym ∈ fp.globals, name sym = i
  balance _ _ := True

def event (f : FieldId) (e : Entry) : Write Nat :=
  ⟨.store, e.fileOffset, some f, 8, some e.implementation⟩

def delta (f : FieldId) (a : Installation) (writers : List (Write Nat)) : World Nat :=
  ⟨a.entries.map (event f), writers⟩

def octet (pc k : Nat) := UInt8.ofNat (pc / 256 ^ k)
def bytes (pc : Nat) := (List.range 8).map (octet pc)
def decode (a : Installation) (data : List UInt8) : Option Nat :=
  (a.entries.find? fun e => bytes e.linkedCode.value == data).map Entry.implementation

def readSlot (a : Installation) (slot : PhysAddr) (m : PhysicalMemory) : Option Nat :=
  decode a ((List.range 8).map fun i => m (UInt64.ofNat i + slot))

def install (slot : PhysAddr) (e : Entry) (m : PhysicalMemory) :=
  write m slot 8 (octet e.linkedCode.value)

variable {g : Graph} {img : ReadOnly.Image} {obj linked : File} {a : Installation}
  {fp : Footprint.Spec} {limit : Nat} {name : String → Nat} {e : Entry}
  {writers : List (Write Nat)} {slot : PhysAddr} {m : PhysicalMemory}

theorem read_local : Separation.Local (span slot 8) (readSlot a slot) := by
  intro x y agree
  unfold readSlot
  congr 1
  apply List.map_congr_left
  intro j hj
  have lt := List.mem_range.mp hj
  apply agree
  simp only [span, UInt64.add_sub_cancel, UInt64.toNat_ofNat']
  omega

theorem read_install (valid : decode a (bytes e.linkedCode.value) = some e.implementation) :
    readSlot a slot (install slot e m) = some e.implementation := by
  unfold readSlot
  refine Eq.trans (congrArg (decode a) (List.map_congr_left ?_)) valid
  intro j hj
  have lt := List.mem_range.mp hj
  have idx : (UInt64.ofNat j + slot - slot).toNat = j := by
    simp only [UInt64.add_sub_cancel, UInt64.toNat_ofNat']
    omega
  exact (write_at (show span slot 8 (UInt64.ofNat j + slot) by unfold span; rw [idx]; exact lt)).trans
    (congrArg (octet e.linkedCode.value) idx)

structure Checked (f : FieldId) (g : Graph) (img : ReadOnly.Image) (obj linked : File)
    (a : Installation) (fp : Footprint.Spec) (limit : Nat) (writers : List (Write Nat)) : Prop where
  input : a.Bound g img obj linked
  offset : a.field = f.offset
  coverage : (a.entries.map (event f)).filter (Write.touches f 8) = writers
  effects : Footprint.check g img a fp = true
  addresses : ∀ e ∈ a.entries, decode a (bytes e.linkedCode.value) = some e.implementation
  costs : ∀ e ∈ a.entries, ∃ b r n, img.lookup e.implementation = some b ∧
    StepBound.VerifiedReturning b.fn r n ∧ n ≤ limit

theorem Checked.extension (cert : Checked f g img obj linked a fp limit writers)
    {base : World Nat} :
    WorldExtension (spec f g img fp name limit) base (delta f a writers) := by
  refine ⟨cert.coverage, ?_⟩
  intro w mem
  change w ∈ writers at mem
  rw [← cert.coverage] at mem
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  obtain ⟨b, r, n, found, verified, le⟩ := cert.costs e he
  have inside := List.contains_iff_mem.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert.effects).1 e he)
  refine ⟨rfl, rfl, e.implementation, rfl, ⟨⟨b, found, ?_⟩,
    Footprint.confined cert.effects inside, fun _ h => Footprint.sound cert.effects h inside⟩, ?_⟩
  · intro args rt
    obtain ⟨pc, entry, _⟩ := verified args rt
    exact ⟨pc, entry⟩
  intro _ _ _ _ _ _ _ obs
  change Observe _ _ _ _ _ at obs
  cases obs with
  | prefixRun hit entry path =>
    cases Option.some.inj (hit.symm.trans found)
    exact ⟨trivial, Nat.le_trans (verified.bound entry path) le, fun _ h => h.elim, trivial⟩
  | store hit =>
    obtain ⟨sym, hs, eq⟩ := Footprint.store cert.effects hit inside
    refine ⟨trivial, Nat.zero_le _, ?_, trivial⟩
    rintro i ⟨z, hz, rfl⟩
    cases Val.glob.inj (hz.symm.trans eq)
    exact ⟨_, hs, rfl⟩

/-- The monitored slot may be reinstalled any number of times. Peers
may also update any other state, including data on the same page. -/
inductive Change (a : Installation) (slot : PhysAddr) : PhysicalMemory → PhysicalMemory → Prop
  | store {e : Entry} {m : PhysicalMemory} : e ∈ a.entries → Change a slot m (install slot e m)
  | peer {writes : ByteEffects.Region} {m m' : PhysicalMemory} : Separation.Disjoint writes (span slot 8) →
      WritesWithin writes m m' → Change a slot m m'

def monitor (p : Platform) (a : Installation) (slot : PhysAddr) : MachineSemantics p where
  step s _ u := Change a slot s.memory u.memory

private theorem produced {base : World Nat} (mem : e ∈ a.entries) :
    Produced (spec f g img fp name limit) (base.link (delta f a writers)) e.implementation :=
  ⟨event f e, List.mem_append_right _ (List.mem_map_of_mem mem),
    by simp [Write.touches, event, spec], rfl⟩

/-- Log just the selected arm. The family describes possible writers,
whereas this update describes a single completed physical store. -/
theorem Checked.publish (cert : Checked f g img obj linked a fp limit writers)
    {base : World Nat} (inv : WorldInv (spec f g img fp name limit) base)
    (mem : e ∈ a.entries) (slot : PhysAddr) (m : PhysicalMemory) :
    let v := base.link ⟨[event f e], [event f e]⟩
    WorldInv (spec f g img fp name limit) v ∧
    readSlot a slot (install slot e m) = some e.implementation ∧
    Satisfies (spec f g img fp name limit) v e.implementation := by
  intro v
  have all := (cert.extension.preserve inv).produced (produced mem)
  -- These SSA observations depend on the body, independently of link order.
  have sat : Satisfies (spec f g img fp name limit) v e.implementation :=
    ⟨all.1, fun _ _ => all.2 (base.link (delta f a writers)) (fun _ h => h)⟩
  refine ⟨WorldExtension.preserve ?_ inv, read_install (cert.addresses e mem), sat⟩
  refine ⟨by simp [event, Write.touches, spec], ?_⟩
  intro w hw
  have eq : w = event f e := List.mem_singleton.mp hw
  subst w
  exact ⟨rfl, rfl, _, rfl, sat⟩

/-- Derive the binding from byte writes. In particular there is no
premise that an observed value belongs to the proposed target list. -/
theorem Checked.binding (cert : Checked f g img obj linked a fp limit writers)
    {base : World Nat} {s : MachineState P} (mem : e ∈ a.entries) :
    Field.Binding (spec f g img fp name limit) (base.link (delta f a writers))
      (monitor P a slot) {s with memory := install slot e s.memory}
      (fun u _ _ => readSlot a slot u.memory) := by
  constructor
  · intro _ x hx
    cases Option.some.inj ((read_install (slot := slot) (m := s.memory)
      (cert.addresses e mem)).symm.trans hx)
    exact produced mem
  intro u _ v _ step _ x hit
  change readSlot a slot v.memory = some x at hit
  have aux : ∀ {m n}, Change a slot m n → readSlot a slot n = some x →
      readSlot a slot m = some x ∨
      Produced (spec f g img fp name limit) (base.link (delta f a writers)) x := by
    intro m n changeEq read
    cases changeEq with
    | store he =>
      rw [read_install (cert.addresses _ he)] at read
      cases Option.some.inj read
      exact .inr (produced he)
    | peer sep effect => exact .inl ((Separation.disjoint_read read_local sep effect).symm.trans read)
  exact aux step hit

/-- Every installed pointer still resolves after any finite prefix. The
result includes the future-world obligation, even for a saved old load. -/
def Safe (f : FieldId) (g : Graph) (img : ReadOnly.Image) (a : Installation)
    (fp : Footprint.Spec) (limit : Nat) (writers : List (Write Nat)) : Prop :=
  ∀ (name : String → Nat) (base : World Nat), WorldInv (spec f g img fp name limit) base →
    let w := base.link (delta f a writers)
    WorldInv (spec f g img fp name limit) w ∧
    ∀ (P : Platform) (s t : MachineState P) slot e, e ∈ a.entries →
      ∀ (n : Nat) (tr : Trace), tr.length = n →
      Steps (monitor P a slot) {s with memory := install slot e s.memory} tr t →
      ∃ j, readSlot a slot t.memory = some j ∧ Satisfies (spec f g img fp name limit) w j

theorem Checked.safe (cert : Checked f g img obj linked a fp limit writers) :
    Safe f g img a fp limit writers := by
  intro name base inv w
  have valid := cert.extension.preserve inv
  refine ⟨valid, ?_⟩
  intro P s t slot e he _ _ _ path
  have existsRead : ∃ j, readSlot a slot t.memory = some j := by
    refine Steps.invariant_induction (Inv := fun u => ∃ j, readSlot a slot u.memory = some j)
      ?_ path ⟨_, read_install (cert.addresses _ he)⟩
    rintro u _ v ⟨j, hj⟩ step
    have next : ∀ {m n}, Change a slot m n → readSlot a slot m = some j →
        ∃ x, readSlot a slot n = some x := by
      intro m n h initial
      cases h with
      | store mem => exact ⟨_, read_install (cert.addresses _ mem)⟩
      | peer sep eff => exact ⟨_, (Separation.disjoint_read read_local sep eff).trans initial⟩
    exact next step hj
  obtain ⟨j, hit⟩ := existsRead
  exact ⟨j, hit, writer_coverage valid (cert.binding (s := s) (slot := slot) he)
    (i := 0) ⟨_, path⟩ rfl hit⟩

structure Closed (f : FieldId) (g : Graph) (img : ReadOnly.Image) (obj linked : File)
    (a : Installation) (fp : Footprint.Spec) (limit : Nat) (writers : List (Write Nat))
    (site : Use) : Prop where
  dispatch : site.Bound g img obj linked a
  checked : Checked f g img obj linked a fp limit writers
  safe : Safe f g img a fp limit writers
  effects : Footprint.Closed g img site fp

theorem Checked.close (cert : Checked f g img obj linked a fp limit writers) {site : Use}
    (ok : site.check g img a = true) :
    Closed f g img obj linked a fp limit writers site :=
  let use := Use.bound cert.input ok
  ⟨use, cert, cert.safe, Footprint.closed use cert.effects⟩

end Runtime
end Field
end Solver.CallGraph
