import Solver.Certificate.LinkedArray
import Solver.Binary.Import
import Solver.Binary.MemLoop

/-! Preservation of ordered function pointers during ELF64 import installation. -/
namespace Solver.Certificate.LinkedArray
open Solver.Binary.Artifact Solver.Machine.Image Solver.EndToEnd
open Solver.EndToEnd.LinkedBlock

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

private theorem fetch_relocate {array : Symbol} {writes : List (Nat × Val)}
    (apart : ∀ w ∈ writes, separate array w.1 = true)
    (m : Mem) (a n : Nat) (lo : array.addr ≤ a) (hi : a + n ≤ array.addr + array.size) :
    fetch (mirror (relocate m writes)) a n = fetch (mirror m) a n := by
  induction writes generalizing m with
  | nil => rfl
  | cons w ws ih =>
    rw [relocate, List.foldl_cons, ← relocate, ih (fun v hv => apart v (List.mem_cons_of_mem _ hv))]
    have sep := of_decide_eq_true (apart w (by simp))
    let plan : Transfer.Plan := ⟨.fill, .q, false, BitVec.ofNat 64 w.1, 0, w.2⟩
    clear ih
    induction n generalizing a with
    | zero => rfl
    | succ n step =>
      rw [fetch, fetch, step (a + 1) (by omega) (by omega)]
      congr 1
      apply congrArg UInt8.ofBitVec
      apply Transfer.frame 1 plan m (BitVec.ofNat 64 a)
      simp only [Transfer.writes, List.append_nil, Mem.span, plan]
      intro hit
      obtain ⟨j, hj, eq⟩ := List.mem_map.mp hit
      have lt : j < 8 := List.mem_range.mp hj
      rw [← BitVec.ofNat_add] at eq
      have h := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w.1 + j < 2^64 by omega),
        Nat.mod_eq_of_lt (show a < 2^64 by omega)] at h
      omega

/-- This covers any sequence drawn from the certified sites, including prefixes
and repeated bindings. Completeness of the list of loader writes is separate. -/
def Preserved (client provider : File) (img : Image) (array : Symbol)
    (targets : List Symbol) (rows : List Row) : Prop :=
  Verified client img array targets ∧ Imports client provider rows ∧
  ∀ prior (writes : List (Nat × Val)), (∀ w ∈ writes, w.1 ∈ rows.map Row.site) →
    ∀ i (h : i < targets.length),
      (layout array.addr targets.length).load
        (mirror (relocate (LinkedPointer.store img prior) writes)) i = targets[i].addr

theorem preserved {client provider : File} {img : Image} {array : Symbol}
    {targets : List Symbol} {rows : List Row}
    (initial : Verified client img array targets) (imports : Imports client provider rows)
    (ok : (rows.map Row.site).all (separate array) = true) :
    Preserved client provider img array targets rows := by
  refine ⟨initial, imports, fun prior writes sites i h => ?_⟩
  have apart := fun w hw => List.all_eq_true.mp ok _ (sites w hw)
  have len := initial.2.2.1
  change LinkedTable.unsigned (fetch _ (array.addr + i * 8) 8) = _
  rw [fetch_relocate apart _ _ _ (by omega) (by omega)]
  exact ((initial.2.2.2 prior).2 i h).1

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
  ∀ prior (writes : List (Nat × Val)), (∀ w ∈ writes, w.1 ∈ rows.map Row.site) →
    ∀ i (h : i < targets.length) (off n : Nat), off + n ≤ targets[i].size →
      let m := relocate (LinkedPointer.store img prior) writes
      let pc := (layout array.addr targets.length).load (mirror m) i
      Solver.Isa.Jit.Expansion.X64.fetch m (BitVec.ofNat 64 pc + BitVec.ofNat 64 off) n =
        (client.slice (text.off + (targets[i].addr - text.base) + off) n).map UInt8.toBitVec

theorem preservedCode {client provider : File} {img : Image} {text : Mapping}
    {array : Symbol} {targets : List Symbol} {rows : List Row}
    (stable : Preserved client provider img array targets rows)
    (valid : text.ok client) (mem : text.segment client ∈ img.segments)
    (ok : checkCode text targets rows = true) :
    PreservedCode client provider img text array targets rows := by
  refine ⟨stable, valid, mem, fun prior writes sites i h off n bound => ?_⟩
  have checked := List.all_eq_true.mp ok targets[i] (List.getElem_mem h)
  obtain ⟨extent, apart⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨lo, hi⟩ := of_decide_eq_true extent
  have frame := fun w hw => List.all_eq_true.mp apart _ (sites w hw)
  have loaded := (stable.1.2.2.2 prior).1
  dsimp only
  rw [stable.2.2 prior writes sites i h, ← BitVec.ofNat_add, LinkedPointer.fetch_mirror,
    fetch_relocate frame _ _ _ (by omega) (by omega),
    fetch_slice valid mem loaded (by omega) (by omega)]
  rw [show text.off + (targets[i].addr + off - text.base) =
    text.off + (targets[i].addr - text.base) + off by omega]

end Solver.Certificate.LinkedArray
