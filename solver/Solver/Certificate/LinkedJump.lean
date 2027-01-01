import Solver.Certificate.LinkedValue
import Solver.EndToEnd.LinkedPointer

/-! A RIP-relative indirect jump through a relocated ELF64 pointer.
Instruction fetch and the quadword read share one patched x86 store.
The dynamic loader supplies the value, including on a lazy binding path. -/
namespace Solver.Certificate.LinkedJump
open Solver.Core Solver.Machine.Image Solver.Machine.Relocation
open Solver.Machine.Arch.X86 _root_.X86
open Solver.EndToEnd.LinkedBlock (mirror)
open LinkedValue

private def word : List UInt8 → Val
  | [] => 0
  | b :: bs => (word bs <<< 8) ||| b.toBitVec.setWidth 64

private theorem read_word (m : Mem) (a n : Nat) :
    m.readN (BitVec.ofNat 64 a) n = word (fetch (mirror m) a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Mem.readN, fetch, word, ← ih, BitVec.ofNat_add]
    rfl

private def bytesOf (v : Val) := (Klean.Isa.bytesOf v).map fun b => UInt8.ofNat b.toNat

private theorem word_bytes (v : Val) : word (bytesOf v) = v := by
  have byte (x : Val) :
      (UInt8.ofNat (BitVec.ofNat 8 (x.toNat % 256)).toNat).toBitVec = x.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [bytesOf, Klean.Isa.bytesOf, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
    List.map_cons, List.map_nil, word, byte]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  rw [← BitVec.getLsbD_eq_getElem]
  grind

theorem read_slot {l : LinkedImage.Layout} {slot kind : Nat} {m : Mem}
    (values : Nat → Val) (ok : admissible l.img (l.fixes values) = true)
    (member : (⟨slot, kind⟩ : LinkedImage.Slot) ∈ l.slots)
    (loaded : Loaded (patch l.img (l.fixes values)) (mirror m)) :
    m.readSize .q (BitVec.ofNat 64 slot) = values slot := by
  have mem : (⟨slot, bytesOf (values slot)⟩ : Fix) ∈ l.fixes values :=
    List.mem_map.mpr ⟨_, member, rfl⟩
  have win : window (patch l.img (l.fixes values)) (fun _ => true) slot 8 =
      some (bytesOf (values slot)) := by
    simpa only [bytesOf, List.length_map, Klean.Isa.bytesOf_length] using window_patch ok mem
  rw [Mem.readSize, Size.bytes, read_word, (loaded.sealed _).fetch_eq win, word_bytes]

def jump (pc slot n : Nat) : Solver.Binary.Insn :=
  let disp := BitVec.ofNat 64 slot - (BitVec.ofNat 64 pc + BitVec.ofNat 64 n)
  .user ⟨.jmp (.indirect (.mem {ripRel := true, disp})), n⟩

def check (pc slot kind : Nat) (bs : List UInt8) : Bool :=
  decide (pc + bs.length ≤ 2^64 ∧ slot + 8 ≤ 2^64 ∧ (kind = 6 ∨ kind = 7) ∧
    Solver.Binary.decode bs = some (jump pc slot bs.length))


theorem execute {pc slot : Nat} {bs : List UInt8} {s : System} {v : Val}
    (dec : Solver.Binary.decode bs = some (jump pc slot bs.length))
    (lens : widths s = [bs.length]) (live : (arch s).isa.stopped = false)
    (rip : (arch s).isa.rip.toNat = pc) (code : fetch s.memory pc bs.length = bs)
    (ptr : (arch s).isa.mem.readSize .q (BitVec.ofNat 64 slot) = v)
    (can : canonical v = true) :
    let z := put s (retire (arch s) ((arch s).isa.setRip v)) []
    Run s [.tau] z := by
  intro z
  have addr : (arch s).isa.rip + BitVec.ofNat 64 bs.length +
      (BitVec.ofNat 64 slot - (BitVec.ofNat 64 pc + BitVec.ofNat 64 bs.length)) =
      BitVec.ofNat 64 slot := by
    rw [← rip, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm _ (_ - _), BitVec.sub_add_cancel]
  refine .next (t := z) ?_ ⟨rfl, ?_⟩ (.done ?_)
  · simp [issue, lens, live, rip, code, dec, jump, Solver.Binary.effect, X86.step,
      Cpu.readOperand, Ea.addr, Ea.offset, addr, Cpu.readMem, ptr, Cpu.setRipChecked, can,
      z, Cpu.setRip, guard]
  · simp [arch, z, put, retire, Cpu.setRip]
  · simp [z, widths, put]

def start (s : System) (img : Image) (n : Nat) : System :=
  let m := Solver.EndToEnd.LinkedPointer.store img (arch s).isa.mem
  put { s with memory := mirror m } { arch s with isa.mem := m } [n]

/-- The slot is identified by address and relocation kind. This proves the
transfer for every canonical resolution, without trusting a symbol lookup. -/
def Verified (addr bias site kind : Nat) (bs : List UInt8) : Prop :=
  ∀ file l, LinkedImage.layout file bias = some l →
    LinkedImage.valid l (fun _ => 0) = true →
    LinkedImage.project l (addr + bias) bs.length = some bs →
    (⟨site + bias, kind⟩ : LinkedImage.Slot) ∈ l.slots →
    ∀ (values : Nat → Val) (s : System), (arch s).isa.stopped = false →
    (arch s).isa.rip.toNat = addr + bias → canonical (values (site + bias)) = true →
    let t := start s (patch l.img (l.fixes values)) bs.length
    let v := values (site + bias)
    ContractSatisfied machine t (contract t [.tau] (.tail v.toNat)) ∧
      Steps machine t [.tau] (put t (retire (arch t) ((arch t).isa.setRip v)) [])

theorem verified {addr bias site kind : Nat} {bs : List UInt8}
    (ok : check (addr + bias) (site + bias) kind bs = true) :
    Verified addr bias site kind bs := by
  intro file l _ valid span member values s live rip can t v
  rw [LinkedImage.valid_values l _ values] at valid
  obtain ⟨admiss, clear⟩ := Bool.and_eq_true_iff.mp valid
  have image := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp admiss).1).1
  have loaded := Solver.EndToEnd.LinkedPointer.store_loaded
    (patch_check image (l.fixes values)) (arch s).isa.mem
  have before : Sealed l.img (LinkedLeaf.text l.img) t.memory := by
    intro a b h
    exact loaded.sealed _ a b ((sealedByte_untouched admiss (avoids_sound clear) a).trans h)
  have alive : (arch t).isa.stopped = false := by simpa [t, start, arch, put, Cpu.stopped] using live
  unfold check at ok
  have run := execute (s := t) (v := v) (of_decide_eq_true ok).2.2.2
    (by simp [t, start, widths, put]) alive (by simpa [t, start, arch, put] using rip)
    (before.fetch_eq span) (by simpa [t, start, arch, put] using read_slot values admiss member loaded)
    can
  exact ⟨run.satisfies alive trivial (by simp [Result.post, arch, put, retire, Cpu.setRip]), run.steps⟩

end Solver.Certificate.LinkedJump
