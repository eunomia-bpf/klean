import Solver.Certificate.LinkedArrayPartial
import Solver.Binary.Decode

/-! Decode exact instruction windows through both pointer paths after installation. -/
namespace Solver.Certificate.LinkedArray
open Solver.Machine.Image Solver.Binary.Artifact Solver.Binary.Import
open Solver.EndToEnd Solver.EndToEnd.LinkedBlock X86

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

end Solver.Certificate.LinkedArray
