import Solver.EndToEnd.LinkedPointer

/-! Absolute ELF64 function arrays in the initial store. The ordered list of
names is a proposal. The kernel checks the object and each indexed destination
against the same file, including repeated targets and the final slot. -/
namespace Solver.Certificate.LinkedArray
open Solver.Binary.Artifact Solver.Machine.Image Solver.EndToEnd
open Solver.EndToEnd.LinkedBlock

structure Symbol where
  name : List UInt8
  table : Nat
  index : Nat
  addr : Nat
  size : Nat

def Symbol.matches (s : Symbol) (f : File) (code : Bool) : Bool :=
  f.symbol s.table s.index s.addr s.size code (some s.name)

def layout (base count : Nat) : LinkedTable.Layout :=
  ⟨base, 8, 8, count, LinkedTable.absolute⟩

def inspect (f : File) (data text : Mapping) (array : Symbol) (targets : List Symbol) : Bool :=
  array.matches f false && array.size == targets.length * 8 &&
  (List.range targets.length).all fun i =>
    match targets[i]? with
    | none => false
    | some dst =>
      let slot := array.addr + i * 8
      dst.matches f true &&
      decide (data.base ≤ slot ∧ slot+8 ≤ data.base+data.len ∧
        text.base ≤ dst.addr ∧ dst.addr+dst.size ≤ text.base+text.len) &&
      LinkedTable.unsigned (f.slice (data.off + (slot-data.base)) 8) == dst.addr

/-- An in-bounds load from the initial x86 store yields the named function
at this index. No assertion about later relocation or execution of the caller. -/
def Verified (f : File) (img : Image) (array : Symbol) (targets : List Symbol) : Prop :=
  parse f.bytes false = some img ∧ array.matches f false = true ∧
  array.size = targets.length * 8 ∧
  ∀ prior, let m := mirror (LinkedPointer.store img prior)
    Loaded img m ∧ ∀ i (h : i < targets.length),
      (layout array.addr targets.length).load m i = targets[i].addr ∧
      targets[i].matches f true = true ∧
      ∃ g ∈ img.segments, g.exec = true ∧ g.base ≤ targets[i].addr ∧
        targets[i].addr + targets[i].size ≤ g.base + g.data.size

theorem verified {f : File} {img : Image} {data text : Mapping}
    {array : Symbol} {targets : List Symbol} {exec : Bool}
    (parsed : parse f.bytes false = some img)
    (dv : data.ok f) (dm : data.segment f exec ∈ img.segments)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : inspect f data text array targets = true) :
    Verified f img array targets := by
  simp only [inspect, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨obj, len⟩, each⟩ := ok
  refine ⟨parsed, obj, len, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, fun i h => ?_⟩
  have slot := each i (List.mem_range.mpr h)
  simp only [List.getElem?_eq_getElem h, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at slot
  obtain ⟨⟨sym, lo, hi, start, stop⟩, addr⟩ := slot
  refine ⟨?_, sym, text.segment f, tm, rfl, start, ?_⟩
  · change LinkedTable.unsigned (fetch _ (array.addr + i * 8) 8) = _
    rw [fetch_slice dv dm loaded lo hi, addr]
  · rw [Mapping.segment, File.segment_size, Nat.min_eq_left tv.1, Nat.add_sub_cancel_left]
    exact stop

end Solver.Certificate.LinkedArray
