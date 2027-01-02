import Solver.Certificate.LinkedArray
import Solver.Binary.Import
import Solver.Binary.Forward
import Solver.Binary.Save
import Solver.Binary.Decode

/-! Preservation of ordered function pointers during ELF64 import installation,
including dispatch and import reads at intermediate installation boundaries. -/
namespace Solver.Certificate.LinkedArray
open Solver.Binary Solver.Binary.Artifact Solver.Binary.Import Solver.Machine.Image
open Solver.EndToEnd Solver.EndToEnd.LinkedBlock

/-- Both half-open spans must fit in the address space before comparing them. -/
def separate (array : Symbol) (site : Nat) : Bool :=
  decide (array.addr + array.size ≤ 2^64 ∧ site + 8 ≤ 2^64 ∧
    (site + 8 ≤ array.addr ∨ array.addr + array.size ≤ site))

open Solver.Binary Solver.Binary.Import X86

/-- Each row carries the existing two-file receipt, with its own text mapping. -/
inductive Imports (client provider : File) : List Row → Prop where
  | nil : Imports client provider []
  | cons {text r rs} : Receipt client provider text r → Imports client provider rs →
      Imports client provider (r :: rs)

/-- The order and the values installed by the loader are arbitrary. -/
def relocate (m : Mem) (writes : List (Nat × Val)) : Mem :=
  writes.foldl (fun acc w => acc.writeSize .q (BitVec.ofNat 64 w.1) w.2) m

/-- A qword relocation preserves every byte outside its nonwrapping span. -/
theorem relocate_byte (m : Mem) (writes : List (Nat × Val)) (a : UInt64)
    (apart : ∀ w ∈ writes, w.1 + 8 ≤ 2^64 ∧ (a.toNat < w.1 ∨ w.1 + 8 ≤ a.toNat)) :
    mirror (relocate m writes) a = mirror m a := by
  induction writes generalizing m with
  | nil => rfl
  | cons w ws ih =>
    rw [relocate, List.foldl_cons, ← relocate, ih _ (fun v hv => apart v (List.mem_cons_of_mem _ hv))]
    have sep := apart w (by simp)
    let plan : Transfer.Plan := ⟨.fill, .q, false, BitVec.ofNat 64 w.1, 0, w.2⟩
    apply congrArg UInt8.ofBitVec
    apply Transfer.frame 1 plan m a.toBitVec
    simp only [Transfer.writes, List.append_nil, Mem.span, plan]
    intro hit
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp hit
    have lt : j < 8 := List.mem_range.mp hj
    rw [← BitVec.ofNat_add] at eq
    have h := congrArg BitVec.toNat eq
    change (w.1 + j) % 2^64 = a.toNat at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

private theorem fetch_relocate {array : Symbol} {writes : List (Nat × Val)}
    (apart : ∀ w ∈ writes, separate array w.1 = true)
    (m : Mem) (a n : Nat) (lo : array.addr ≤ a) (hi : a + n ≤ array.addr + array.size) :
    fetch (mirror (relocate m writes)) a n = fetch (mirror m) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n step =>
    rw [fetch, fetch, step (a + 1) (by omega) (by omega)]
    congr 1
    apply relocate_byte
    intro w hw
    have sep := of_decide_eq_true (apart w hw)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show a < 2^64 by omega)]
    omega

/-- This covers any sequence drawn from the certified sites, including prefixes
and repeated bindings. Completeness of the list of loader writes is separate. -/
def Preserved (client provider : File) (img : Image) (array : Symbol)
    (targets : List Symbol) (rows : List Row) : Prop :=
  Verified client img array targets ∧ Imports client provider rows ∧
  ∀ m : Mem, Loaded img (mirror m) →
    ∀ writes : List (Nat × Val), (∀ w ∈ writes, w.1 ∈ rows.map Row.site) →
    ∀ i (h : i < targets.length),
      (layout array.addr targets.length).load
        (mirror (relocate m writes)) i = targets[i].addr

theorem preserved {client provider : File} {img : Image} {array : Symbol}
    {targets : List Symbol} {rows : List Row}
    (initial : Verified client img array targets) (imports : Imports client provider rows)
    (ok : (rows.map Row.site).all (separate array) = true) :
    Preserved client provider img array targets rows := by
  refine ⟨initial, imports, fun m loaded writes sites i h => ?_⟩
  have apart := fun w hw => List.all_eq_true.mp ok _ (sites w hw)
  have len := initial.2.2.1
  change LinkedTable.unsigned (fetch _ (array.addr + i * 8) 8) = _
  rw [fetch_relocate apart _ _ _ (by omega) (by omega)]
  exact (initial.2.2.2.2 _ loaded i h).1

/-- Check the complete executable extent, including its last byte, against
every proposed import site. Multiple slots may select the same symbol. -/
def checkCode (text : Mapping) (targets : List Symbol) (rows : List Row) : Bool :=
  targets.all fun dst =>
    decide (text.base ≤ dst.addr ∧ dst.addr + dst.size ≤ text.base + text.len) &&
    (rows.map Row.site).all (separate dst)

/-- Fetch through the actual relocated slot in the same x86 memory. The
window can be the whole function or any instruction within its extent.
This does not establish that a caller selects a particular index. -/
def PreservedCode (client provider : File) (img : Image) (text : Mapping)
    (array : Symbol) (targets : List Symbol) (rows : List Row) : Prop :=
  Preserved client provider img array targets rows ∧
  text.ok client ∧ text.segment client ∈ img.segments ∧
  ∀ m : Mem, Loaded img (mirror m) →
    ∀ writes : List (Nat × Val), (∀ w ∈ writes, w.1 ∈ rows.map Row.site) →
    ∀ i (h : i < targets.length) (off n : Nat), off + n ≤ targets[i].size →
      let m := relocate m writes
      let pc := (layout array.addr targets.length).load (mirror m) i
      Solver.Isa.Jit.Expansion.X64.fetch m (BitVec.ofNat 64 pc + BitVec.ofNat 64 off) n =
        (client.slice (text.off + (targets[i].addr - text.base) + off) n).map UInt8.toBitVec

theorem preservedCode {client provider : File} {img : Image} {text : Mapping}
    {array : Symbol} {targets : List Symbol} {rows : List Row}
    (stable : Preserved client provider img array targets rows)
    (valid : text.ok client) (mem : text.segment client ∈ img.segments)
    (ok : checkCode text targets rows = true) :
    PreservedCode client provider img text array targets rows := by
  refine ⟨stable, valid, mem, fun m loaded writes sites i h off n bound => ?_⟩
  have checked := List.all_eq_true.mp ok targets[i] (List.getElem_mem h)
  obtain ⟨extent, apart⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨lo, hi⟩ := of_decide_eq_true extent
  have frame := fun w hw => List.all_eq_true.mp apart _ (sites w hw)
  dsimp only
  rw [stable.2.2 m loaded writes sites i h, ← BitVec.ofNat_add, LinkedPointer.fetch_mirror,
    fetch_relocate frame _ _ _ (by omega) (by omega),
    fetch_slice valid mem loaded (by omega) (by omega)]
  rw [show text.off + (targets[i].addr + off - text.base) =
    text.off + (targets[i].addr - text.base) + off by omega]

/-- Each slot must fit without wrapping. The modular distance test also
rejects partial overlap and duplicate sites, independent of row order. -/
def checkSlots (rows : List Row) : Bool :=
  rows.all (fun r => decide (r.site + 8 ≤ 2^64)) &&
  decide ((rows.map fun r => BitVec.ofNat 64 r.site).Pairwise Save.Separate)

private def installationWrites (bias : Val) (rows : List Row) : List (Nat × Val) :=
  rows.map fun r => (r.site, bias + BitVec.ofNat 64 r.pc)

/-- Install every entry at the same provider bias using the relocation
writes covered by the dispatch load and fetch theorems above. -/
def install (m : Mem) (bias : Val) (rows : List Row) : Mem :=
  relocate m (installationWrites bias rows)

private theorem install_eq (m : Mem) (bias : Val) (rows : List Row) :
    install m bias rows = Save.write 0#64 m
      (rows.map fun r => (BitVec.ofNat 64 r.site, bias + BitVec.ofNat 64 r.pc)) := by
  induction rows generalizing m with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, Save.write, BitVec.zero_add, ← ih]
    rfl

/-- Addresses outside all eight-byte slots are unchanged, even for an
incomplete batch or repeated writes. -/
theorem install_frame (m : Mem) (bias : Val) (rows : List Row) (q : Val)
    (outside : ∀ r ∈ rows, q ∉ Mem.span .q (BitVec.ofNat 64 r.site)) :
    (install m bias rows).read q = m.read q := by
  rw [install_eq]
  apply Save.frame
  intro x hx
  rw [List.map_map] at hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  rw [BitVec.zero_add]
  exact outside r hr

/-- Every permutation of the complete batch leaves all listed slots bound
in the same final memory. Address addition is modulo 2^64. Provider choice
and runtime placement remain external. -/
def Installed (client provider : File) (rows : List Row) : Prop :=
  Imports client provider rows ∧ ∀ (m : Mem) (bias : Val) (order : List Row),
    rows.Perm order → ∀ r ∈ rows, r.site + 8 ≤ 2^64 ∧
      (install m bias order).readSize .q (BitVec.ofNat 64 r.site) = bias + BitVec.ofNat 64 r.pc

theorem install_read {rows : List Row} (ok : checkSlots rows = true)
    (m : Mem) (bias : Val) (order : List Row) (perm : rows.Perm order)
    (r : Row) (hr : r ∈ rows) :
    r.site + 8 ≤ 2^64 ∧
      (install m bias order).readSize .q (BitVec.ofNat 64 r.site) = bias + BitVec.ofNat 64 r.pc := by
  simp only [checkSlots, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1 r hr, ?_⟩
  let word := fun s : Row => (BitVec.ofNat 64 s.site, bias + BitVec.ofNat 64 s.pc)
  have apart : ((order.map word).map Prod.fst).Pairwise Save.Separate := by
    rw [List.map_map]
    exact (perm.map (fun s => BitVec.ofNat 64 s.site)).pairwise ok.2 (fun h => h.symm)
  rw [install_eq]
  simpa only [word, BitVec.zero_add] using
    Save.readWord 0#64 m (order.map word) apart (word r) (List.mem_map_of_mem (perm.mem_iff.mp hr))

theorem installed {client provider : File} {rows : List Row}
    (imports : Imports client provider rows) (ok : checkSlots rows = true) :
    Installed client provider rows :=
  ⟨imports, install_read ok⟩

private theorem slot_byte {a b : Mem} {site : Nat} {q : Val}
    (hit : q ∈ Mem.span .q (BitVec.ofNat 64 site))
    (same : a.readSize .q (BitVec.ofNat 64 site) = b.readSize .q (BitVec.ofNat 64 site)) :
    a.read q = b.read q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hit
  have lt : j < 8 := List.mem_range.mp hj
  rw [← BitVec.ofNat_add, ← Transfer.Forward.load_byte a site 8 j (by decide) lt,
    ← Transfer.Forward.load_byte b site 8 j (by decide) lt]
  exact congrArg (fun v : Val => (v >>> (8 * j)).setWidth 8) same

private theorem install_one (m : Mem) (bias : Val) (r : Row) :
    (install m bias [r]).readSize .q (BitVec.ofNat 64 r.site) = bias + BitVec.ofNat 64 r.pc := by
  rw [install_eq, List.map_singleton, Save.write, BitVec.zero_add, Save.write]
  exact Solver.Machine.Arch.X86.readBack _ _ _

/-- A schedule may repeat completed rows, but must cover all of them. -/
def Covers (schedule done : List Row) : Prop :=
  schedule ⊆ done ∧ done ⊆ schedule

/-- At each byte, either the remaining writes still cover it or the current
value already agrees with the completed batch. Each hit writes the same
certified value, even if other rows have yet to be installed. -/
theorem coveringReads {rows schedule : List Row} (cover : Covers schedule rows)
    (m : Mem) (bias : Val)
    (bound : ∀ r ∈ rows, (install m bias rows).readSize .q (BitVec.ofNat 64 r.site) =
      bias + BitVec.ofNat 64 r.pc) (q : Val) :
    (install m bias schedule).read q = (install m bias rows).read q := by
  let outside := fun (xs : List Row) => ∀ r ∈ xs, q ∉ Mem.span .q (BitVec.ofNat 64 r.site)
  suffices ∀ (xs : List Row), xs ⊆ rows → ∀ current : Mem,
      (outside xs → current.read q = (install m bias rows).read q) →
      (install current bias xs).read q = (install m bias rows).read q by
    exact this schedule cover.1 m fun out =>
      (install_frame m bias rows q (fun r hr => out r (cover.2 hr))).symm
  intro xs
  induction xs with
  | nil => exact fun _ _ agree => agree (by simp [outside])
  | cons r rs ih =>
    intro sub current agree
    apply ih (fun _ h => sub (.tail _ h)) (install current bias [r])
    intro out
    by_cases hit : q ∈ Mem.span .q (BitVec.ofNat 64 r.site)
    · exact slot_byte hit ((install_one current bias r).trans (bound r (sub (.head _))).symm)
    · rw [install_frame current bias [r] q (by simpa using hit)]
      exact agree (by simp only [outside, List.forall_mem_cons]; exact ⟨hit, out⟩)

/-- For a fixed initial memory and bias, every complete order produces
the same byte reads. Retries may repeat or omit any of the rows. -/
structure StableInstallation (client provider : File) (rows : List Row) : Prop where
  slots : Installed client provider rows
  reads : ∀ (m : Mem) (bias : Val) (order retry : List Row), rows.Perm order →
    retry ⊆ rows → ∀ q : Val,
      (install (install m bias order) bias retry).read q = (install m bias rows).read q

theorem stableInstallation {client provider : File} {rows : List Row}
    (slots : Installed client provider rows) : StableInstallation client provider rows := by
  refine ⟨slots, fun m bias order retry perm subset q => ?_⟩
  have cover : Covers (order ++ retry) rows := by
    refine ⟨fun _ h => ?_, fun _ h => List.mem_append_left _ (perm.mem_iff.mp h)⟩
    exact (List.mem_append.mp h).elim perm.mem_iff.mpr (fun h => subset h)
  have same := coveringReads cover m bias (fun r hr => (slots.2 m bias rows (.refl _) r hr).2) q
  simpa only [install, installationWrites, List.map_append, relocate, List.foldl_append] using same

/-- Keep the client at its link addresses and shift all provider segments
by one common bias. File data, sizes and permissions stay unchanged. -/
def joined (c p : Image) (bias : Nat) : Image :=
  ⟨c.entry, c.segments ++ p.segments.map fun g => { g with base := g.base + bias }⟩

private theorem lookup {client provider : File} {rows : List Row}
    (imports : Imports client provider rows) {r : Row} (hr : r ∈ rows) :
    ∃ text, Receipt client provider text r := by
  induction imports with
  | nil => contradiction
  | cons proof _ ih =>
    rcases List.mem_cons.mp hr with rfl | tail
    · exact ⟨_, proof⟩
    · exact ih tail

theorem segments_apart {xs ys : List Segment} {x y : Segment}
    (ok : separated (xs ++ ys) = true) (hx : x ∈ xs) (hy : y ∈ ys) :
    disjoint x y = true := by
  induction xs with
  | nil => contradiction
  | cons g gs ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp hx with rfl | later
    · exact List.all_eq_true.mp head _ (List.mem_append_right _ hy)
    · exact ih tail later

/-- Read each installed import pointer and fetch through it in the same
memory. Unsized symbols contribute just the entry byte. This describes a
checked layout and batch of writes, independent of runtime resolution. -/
structure Fetched (client provider : File) (c p : Image) (bias : Nat) (rows : List Row) : Prop where
  consumer : parse client.bytes false = some c
  library : parse provider.bytes false = some p
  layout : Solver.Machine.Image.check (joined c p bias) = true
  slots : Installed client provider rows
  witness : ∀ r ∈ rows, ∃ text, Receipt client provider text r
  fetch : ∀ r ∈ rows, ∀ text, Receipt client provider text r →
    ∀ (prior : Mem) (order : List Row), rows.Perm order →
    ∀ off n : Nat, off + n ≤ max 1 r.size →
      let m := install (LinkedPointer.store (joined c p bias) prior) (BitVec.ofNat 64 bias) order
      let pc := m.readSize .q (BitVec.ofNat 64 r.site)
      Solver.Isa.Jit.Expansion.X64.fetch m (pc + BitVec.ofNat 64 off) n =
        (provider.slice (text.off + (r.pc - text.base) + off) n).map UInt8.toBitVec

theorem fetched {client provider : File} {c p : Image} {bias : Nat} {rows : List Row}
    (consumer : parse client.bytes false = some c) (library : parse provider.bytes false = some p)
    (ok : Solver.Machine.Image.check (joined c p bias) = true)
    (bindings : Installed client provider rows) :
    Fetched client provider c p bias rows := by
  refine ⟨consumer, library, ok, bindings, fun _ hr => lookup bindings.1 hr, ?_⟩
  intro r hr text proof
  obtain ⟨img, parsed, valid, member, lo, hi, _⟩ := proof.2.2
  have : img = p := Option.some.inj (parsed.symm.trans library)
  subst img
  let shifted := { text with base := text.base + bias }
  have target : shifted.segment provider ∈ (joined c p bias).segments := by
    exact List.mem_append_right _ (List.mem_map_of_mem member)
  obtain ⟨bounds, sep⟩ := Bool.and_eq_true_iff.mp ok
  have limit := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp bounds _ target)).2
  change text.base + bias + text.size ≤ 2^64 at limit
  let dst : Symbol := ⟨r.name, r.providerTable, r.target, r.pc + bias, max 1 r.size⟩
  intro prior order perm off n range
  have frame : ∀ w ∈ installationWrites (BitVec.ofNat 64 bias) order,
      separate dst w.1 = true := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    obtain ⟨_, slot⟩ := lookup bindings.1 (perm.mem_iff.mpr hs)
    obtain ⟨clientImg, parsedClient, g, mem, _, start, stop⟩ := slot.2.1
    have : clientImg = c := Option.some.inj (parsedClient.symm.trans consumer)
    subst clientImg
    have d := segments_apart sep mem (show shifted.segment provider ∈
      p.segments.map (fun g => { g with base := g.base + bias }) from List.mem_map_of_mem member)
    simp only [disjoint, Bool.or_eq_true, decide_eq_true_eq] at d
    change g.base + g.size ≤ text.base + bias ∨ text.base + bias + text.size ≤ g.base at d
    have size := valid.2
    have slotBound := (bindings.2 prior (BitVec.ofNat 64 bias) order perm s (perm.mem_iff.mpr hs)).1
    simp only [separate, dst, decide_eq_true_eq]
    omega
  have loaded := LinkedPointer.store_loaded ok prior
  have valid' : shifted.ok provider := valid
  dsimp only
  rw [(bindings.2 _ _ order perm r hr).2, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    LinkedPointer.fetch_mirror, install, fetch_relocate frame _ _ _ (by dsimp [dst]; omega)
      (by dsimp [dst]; omega), fetch_slice valid' target loaded (by dsimp [shifted]; omega)
      (by dsimp [shifted]; omega)]
  rw [show shifted.off + (bias + r.pc + off - shifted.base) =
    text.off + (r.pc - text.base) + off by dsimp [shifted]; omega]

/-- Both pointer paths use the same two images, bias and installation order.
The dispatch index is supplied by the caller. This makes no claim about
which calls execute or how a runtime loader chooses the placement. -/
structure JointFetch (client provider : File) (c p : Image) (bias : Nat)
    (text : Mapping) (array : Symbol) (targets : List Symbol) (rows : List Row) : Prop where
  imports : Fetched client provider c p bias rows
  clientCode : PreservedCode client provider c text array targets rows
  dispatch : ∀ (prior : Mem) (order : List Row), rows.Perm order →
    ∀ i (h : i < targets.length),
      let m := install (LinkedPointer.store (joined c p bias) prior) (BitVec.ofNat 64 bias) order
      let pc := (layout array.addr targets.length).load (mirror m) i
      pc = targets[i].addr ∧ ∀ off n : Nat, off + n ≤ targets[i].size →
        Solver.Isa.Jit.Expansion.X64.fetch m (BitVec.ofNat 64 pc + BitVec.ofNat 64 off) n =
          (client.slice (text.off + (targets[i].addr - text.base) + off) n).map UInt8.toBitVec

theorem jointFetch {client provider : File} {c p : Image} {bias : Nat}
    {text : Mapping} {array : Symbol} {targets : List Symbol} {rows : List Row}
    (imports : Fetched client provider c p bias rows)
    (stable : PreservedCode client provider c text array targets rows) :
    JointFetch client provider c p bias text array targets rows := by
  refine ⟨imports, stable, fun prior order perm i h => ?_⟩
  let m := LinkedPointer.store (joined c p bias) prior
  have loaded : Loaded c (mirror m) :=
    fun g hg => LinkedPointer.store_loaded imports.layout prior g (List.mem_append_left _ hg)
  let writes := installationWrites (BitVec.ofNat 64 bias) order
  have sites : ∀ w ∈ writes, w.1 ∈ rows.map Row.site := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    exact List.mem_map_of_mem (perm.mem_iff.mpr hr)
  exact ⟨stable.1.2.2 m loaded writes sites i h, stable.2.2.2 m loaded writes sites i h⟩

/-- A byte outside all eight-byte import slots of the client. -/
def OutsideSlots (rows : List Row) (a : Nat) : Prop :=
  ∀ r ∈ rows, a < r.site ∨ r.site + 8 ≤ a

/-- The three regions of a checked placement after any sequence of writes
to the listed import slots. Segment bytes include the zero-filled tail. -/
structure MemoryPreserved (c p : Image) (bias : Nat) (rows : List Row)
    (prior m : Mem) : Prop where
  client : ∀ g ∈ c.segments, ∀ a, g.covers a = true → OutsideSlots rows a →
    mirror m (UInt64.ofNat a) = g.byte a
  provider : ∀ g ∈ p.segments, ∀ a, g.covers a = true →
    mirror m (UInt64.ofNat (a + bias)) = g.byte a
  outside : ∀ a : UInt64, Solver.Machine.Image.find (joined c p bias) a.toNat = none →
    mirror m a = mirror prior a

/-- The checked slot extents lie inside client segments. Neither the values
written nor the order, multiplicity or completeness of the writes matters. -/
theorem memoryPreserved {client provider : File} {c p : Image} {bias : Nat} {rows : List Row}
    (cert : Fetched client provider c p bias rows)
    (prior : Mem) (writes : List (Nat × Val))
    (sites : ∀ w ∈ writes, w.1 ∈ rows.map Row.site) :
    MemoryPreserved c p bias rows prior
      (relocate (LinkedPointer.store (joined c p bias) prior) writes) := by
  let m := LinkedPointer.store (joined c p bias) prior
  have loaded := LinkedPointer.store_loaded cert.layout prior
  obtain ⟨bounds, sep⟩ := Bool.and_eq_true_iff.mp cert.layout
  have limit (g : Segment) (hg : g ∈ (joined c p bias).segments) : g.base + g.size ≤ 2^64 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp bounds g hg)).2
  have slot (r : Row) (hr : r ∈ rows) :
      ∃ g ∈ c.segments, g.base ≤ r.site ∧ r.site + 8 ≤ g.base + g.size := by
    obtain ⟨_, receipt⟩ := cert.witness r hr
    obtain ⟨img, parsed, g, mem, _, lo, hi⟩ := receipt.2.1
    have : img = c := Option.some.inj (parsed.symm.trans cert.consumer)
    subst img
    exact ⟨g, mem, lo, hi⟩
  have frame (a : UInt64) (away : OutsideSlots rows a.toNat) :
      mirror (relocate m writes) a = mirror m a := by
    apply relocate_byte
    intro w hw
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp (sites w hw)
    obtain ⟨g, mem, _, hi⟩ := slot r hr
    rw [← eq]
    exact ⟨Nat.le_trans hi (limit g (List.mem_append_left _ mem)), away r hr⟩
  have covered (g : Segment) (hg : g ∈ (joined c p bias).segments) (a : Nat)
      (cov : g.covers a = true) (away : OutsideSlots rows a) :
      mirror (relocate m writes) (UInt64.ofNat a) = g.byte a := by
    have hi := limit g hg
    have lt := of_decide_eq_true (Bool.and_eq_true_iff.mp cov).2
    refine (frame _ ?_).trans (loaded g hg a cov)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show a < 2^64 by omega)]
  constructor
  · exact fun g hg => covered g (List.mem_append_left _ hg)
  · intro g hg a cov
    let shifted := { g with base := g.base + bias }
    have mem : shifted ∈ p.segments.map (fun s => { s with base := s.base + bias }) :=
      List.mem_map_of_mem hg
    simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cov
    have hit : shifted.covers (a + bias) = true := by
      simp only [Segment.covers, shifted, Bool.and_eq_true, decide_eq_true_eq]
      omega
    refine (covered shifted (List.mem_append_right _ mem) _ hit ?_).trans ?_
    · intro r hr
      obtain ⟨s, hs, lo, hi⟩ := slot r hr
      have d := segments_apart sep hs mem
      simp only [disjoint, shifted, Bool.or_eq_true, decide_eq_true_eq] at d
      omega
    · simp only [Segment.byte, shifted, show a + bias - (g.base + bias) = a - g.base by omega]
  · intro a hole
    refine (frame a ?_).trans (LinkedPointer.store_outside prior a hole)
    intro r hr
    obtain ⟨g, hg, lo, hi⟩ := slot r hr
    have miss := List.find?_eq_none.mp hole g (List.mem_append_left _ hg)
    simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at miss
    omega

/-- Compare exact slices, including failed decodes. A proposed subdivision
of the same bytes also supplies the binding required by Binary.step_iff. -/
structure DecodedWindow (m : Mem) (pc : Val) (file : File) (start n : Nat) : Prop where
  decode : Solver.Binary.decode (fetch (mirror m) pc.toNat n) =
    Solver.Binary.decode (file.slice start n)
  bound : ∀ chunks : List (List UInt8), chunks.flatten = file.slice start n →
    Solver.Binary.Bound (Solver.Binary.layout pc.toNat chunks) (mirror m)

private theorem decodedWindow {m : Mem} {pc : Val} {file : File} {start n : Nat}
    (bytes : Solver.Isa.Jit.Expansion.X64.fetch m pc n =
      (file.slice start n).map UInt8.toBitVec) :
    DecodedWindow m pc file start n := by
  have raw := LinkedPointer.fetch_mirror m pc.toNat n
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, bytes] at raw
  have eq : fetch (mirror m) pc.toNat n = file.slice start n :=
    (List.map_inj_right (fun _ _ h => UInt8.eq_of_toBitVec_eq h)).mp raw.symm
  refine ⟨congrArg Solver.Binary.decode eq, fun chunks split => ?_⟩
  apply Solver.Binary.Control.bound_chunks
  rw [← eq] at split
  rw [split, fetch_length]

/-- Both entry addresses come from reads in the installed store. The
caller provides the dispatch index, import receipt and window boundaries. -/
structure JointDecode (client provider : File) (c p : Image) (bias : Nat)
    (text : Mapping) (array : Symbol) (targets : List Symbol) (rows : List Row) : Prop where
  joint : JointFetch client provider c p bias text array targets rows
  dispatch : ∀ (prior : Mem) (order : List Row), rows.Perm order →
    ∀ i (h : i < targets.length), ∀ off n : Nat, off + n ≤ targets[i].size →
      let m := install (LinkedPointer.store (joined c p bias) prior) (BitVec.ofNat 64 bias) order
      let pc := (layout array.addr targets.length).load (mirror m) i
      DecodedWindow m (BitVec.ofNat 64 pc + BitVec.ofNat 64 off) client
        (text.off + (targets[i].addr - text.base) + off) n
  imported : ∀ (prior : Mem) (order : List Row), rows.Perm order →
    ∀ r ∈ rows, ∀ code, Receipt client provider code r →
    ∀ off n : Nat, off + n ≤ max 1 r.size →
      let m := install (LinkedPointer.store (joined c p bias) prior) (BitVec.ofNat 64 bias) order
      let pc := m.readSize .q (BitVec.ofNat 64 r.site)
      DecodedWindow m (pc + BitVec.ofNat 64 off) provider (code.off + (r.pc - code.base) + off) n

theorem jointDecode {client provider : File} {c p : Image} {bias : Nat}
    {text : Mapping} {array : Symbol} {targets : List Symbol} {rows : List Row}
    (joint : JointFetch client provider c p bias text array targets rows) :
    JointDecode client provider c p bias text array targets rows :=
  ⟨joint, fun prior order perm i h off n range =>
    decodedWindow ((joint.dispatch prior order perm i h).2 off n range),
    fun prior order perm r hr code receipt off n range =>
    decodedWindow (joint.imports.fetch r hr code receipt prior order perm off n range)⟩

/-- The pending slots still contain their original eight bytes. -/
def Pending (done todo : List Row) : Prop :=
  ∀ (m : Mem) (bias : Val) (r : Row), r ∈ todo →
    (install m bias done).readSize .q (BitVec.ofNat 64 r.site) =
      m.readSize .q (BitVec.ofNat 64 r.site)

private theorem pending {done todo : List Row}
    (apart : ∀ s ∈ done, ∀ r ∈ todo,
      Save.Separate (BitVec.ofNat 64 s.site) (BitVec.ofNat 64 r.site)) :
    Pending done todo := by
  intro m bias r hr
  induction done generalizing m with
  | nil => rfl
  | cons s ss ih =>
    change (install (m.writeSize .q (BitVec.ofNat 64 s.site)
      (bias + BitVec.ofNat 64 s.pc)) bias ss).readSize .q _ = _
    refine (ih (fun x hx => apart x (.tail _ hx)) _).trans ?_
    have sep := apart s (.head _) r hr
    have word := Save.preserved m (BitVec.ofNat 64 r.site) (BitVec.ofNat 64 s.site) 0#64
      (bias + BitVec.ofNat 64 s.pc) (by rw [BitVec.add_zero]; exact sep.symm)
    rw [BitVec.add_zero] at word
    exact word

variable {client provider : File} {c p : Image} {bias : Nat}
  {text : Mapping} {array : Symbol} {targets : List Symbol} {rows : List Row}

theorem PreservedCode.restrict (stable : PreservedCode client provider c text array targets rows)
    {done : List Row} (sub : done ⊆ rows) (imports : Imports client provider done) :
    PreservedCode client provider c text array targets done := by
  have sites : done.map Row.site ⊆ rows.map Row.site := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map_of_mem (sub hr)
  obtain ⟨⟨initial, _, load⟩, valid, mem, code⟩ := stable
  exact ⟨⟨initial, imports, fun m hm ws hw => load m hm ws (fun w h => sites (hw w h))⟩,
    valid, mem, fun m hm ws hw => code m hm ws (fun w h => sites (hw w h))⟩

theorem Fetched.subset (bindings : Fetched client provider c p bias rows)
    {done : List Row} (sub : done ⊆ rows) : Imports client provider done := by
  induction done with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨_, proof⟩ := bindings.witness r (sub (.head _))
    exact .cons proof (ih (fun _ h => sub (.tail _ h)))

/-- At every cut of every installation order, dispatch and the completed
imports share a store. Unwritten slots retain the words present before
installation, with no assumption about their initial contents. -/
def PartialFetch (client provider : File) (c p : Image) (bias : Nat)
    (text : Mapping) (array : Symbol) (targets : List Symbol) (rows : List Row) : Prop :=
  ∀ done todo, rows.Perm (done ++ todo) →
    JointFetch client provider c p bias text array targets done ∧ Pending done todo

theorem partialFetch (joint : JointFetch client provider c p bias text array targets rows)
    (ok : checkSlots rows = true) :
    PartialFetch client provider c p bias text array targets rows := by
  intro done todo perm
  have sub : done ⊆ rows := fun _ h => perm.mem_iff.mpr (List.mem_append_left _ h)
  have receipts := joint.imports.subset sub
  simp only [checkSlots, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have pair := (perm.map (fun r => BitVec.ofNat 64 r.site)).pairwise ok.2 (fun h => h.symm)
  rw [List.map_append, List.pairwise_append] at pair
  have checked : checkSlots done = true := by
    simp only [checkSlots, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun r hr => ok.1 r (sub hr), pair.1⟩
  exact ⟨jointFetch (fetched joint.imports.consumer joint.imports.library joint.imports.layout
    (installed receipts checked)) (joint.clientCode.restrict sub receipts),
    pending (fun _ hs _ hr => pair.2.2 _ (List.mem_map_of_mem hs) _ (List.mem_map_of_mem hr))⟩

/-- The certificate still lists each slot once. Only the write schedule
may repeat a row, with the same provider and bias throughout. -/
structure RetryFetch (client provider : File) (c p : Image) (bias : Nat)
    (text : Mapping) (array : Symbol) (targets : List Symbol)
    (done todo schedule : List Row) : Prop where
  reads : ∀ (m : Mem) (base q : Val),
    (install m base schedule).read q = (install m base done).read q
  fetch : JointFetch client provider c p bias text array targets schedule
  pending : Pending schedule todo

/-- Apply the partial installation certificate to any interleaving of the
completed writes and their retries. The rest of the batch stays pending. -/
theorem retryFetch (stages : PartialFetch client provider c p bias text array targets rows)
    {done todo schedule : List Row} (cut : rows.Perm (done ++ todo))
    (cover : Covers schedule done) :
    RetryFetch client provider c p bias text array targets done todo schedule := by
  obtain ⟨joint, pending⟩ := stages done todo cut
  have slots := joint.imports.slots.2
  have reads := fun {xs} (h : Covers xs done) (m : Mem) (base : Val) =>
    coveringReads h m base (fun r hr => (slots m base done (.refl _) r hr).2)
  have receipts := joint.imports.subset cover.1
  refine ⟨reads cover, ?_, ?_⟩
  · refine jointFetch (fetched joint.imports.consumer joint.imports.library joint.imports.layout
      ⟨receipts, ?_⟩) (joint.clientCode.restrict cover.1 receipts)
    intro m base order perm r hr
    have reordered : Covers order done :=
      ⟨fun _ h => cover.1 (perm.mem_iff.mpr h), fun _ h => perm.mem_iff.mp (cover.2 h)⟩
    obtain ⟨bound, word⟩ := slots m base done (.refl _) r (cover.1 hr)
    refine ⟨bound, Eq.trans ?_ word⟩
    exact Mem.readN_congr _ _ _ _ fun _ _ => reads reordered m base _
  · intro m base r hr
    refine Eq.trans ?_ (pending m base r hr)
    exact Mem.readN_congr _ _ _ _ fun _ _ => reads cover m base _

end Solver.Certificate.LinkedArray
