import SafeCompCert.CsemDirect.Exec.Run
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.NameIdent
import Klean.Proofs.Bounds
import Klean.Testing.BoundsProg
import Klean.Testing.RingProg
import Klean.Proofs.KernelHelpers
import Klean.Proofs.DynptrSize
import Klean.Proofs.DynptrRdonly
import Klean.Proofs.DynptrSizeof
import Klean.Proofs.DynptrSet
import Klean.Proofs.RingbufTotal
import Klean.Proofs.MinUl
import Klean.Proofs.RingbufAvail
import Klean.Proofs.RingbufAdd
import Klean.Testing.RingbufAddProg
import Klean.Proofs.DynptrSetSize
import Klean.Testing.DynptrSetSizeProg
import Klean.Proofs.RingbufPgOff
import Klean.Testing.RingbufPgOffProg
import Klean.Proofs.DynptrAdv
import Klean.Testing.DynptrAdvProg
import Klean.Proofs.RingbufCommit
import Klean.Testing.RingbufCommitProg
import Klean.Proofs.RingbufWakeup
import Klean.Testing.RingbufWakeupProg
import Klean.Proofs.HexDigit
import Klean.Testing.HexProg
import Klean.Proofs.RingbufHdrWrite
import Klean.Testing.RingbufHdrWriteProg
import Klean.Testing.MinUlProg
import Klean.Testing.RingbufTotalProg
import Klean.Testing.DynptrSetProg
import Klean.Testing.DynptrSizeofProg
import Klean.Testing.DynptrRdonlyProg
import Klean.Testing.RingbufRoundProg
import Klean.Testing.DynptrSizeProg
import Klean.Proofs.RingbufSpace
import Klean.Testing.RingbufSpaceProg
import Klean.Proofs.Posix
import SafeCompCert.CsemDirect.Exec.Libc
import Klean.Testing.PosixProg

/-!
ProofCert non-vacuity witnesses: reachable, returning calls satisfying the
preconditions of the proved C statements (`CSem_fun_pre_reached`), checked in the
kernel via `Exec.checkPreReachedId`.
-/
namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec
open SafeCompCert.NameIdent

/-- Any external specification (none is called before the reached call). -/
def anySpec : ExtSpec := ⟨fun _ _ _ _ _ _ _ _ => False, fun _ _ _ _ _ _ _ _ => False⟩

/-- Argument check for `clamp_nonneg` called from `main` (argument `-3`). -/
def argMinus3 (_m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vint v :: [] => decide (v = (Wrd.repr 32 (-3) : Wrd 32))
  | _ => false

theorem argMinus3_sound (m : Mem) (args : List Val) (h : argMinus3 m args = true) :
    ∃ x : Int, Klean.Bounds.clampSpec.Pre m args x := by
  unfold argMinus3 at h
  split at h
  · rename_i _ ha
    have h' : ha = (Wrd.repr 32 (-3) : Wrd 32) := of_decide_eq_true h
    refine ⟨-3, by constructor <;> decide, by simp [h']⟩
  · cases h

/-- A reachable call of `clamp_nonneg` satisfying its precondition returns. -/
theorem clamp_check :
    checkPreReachedId noExt Klean.Testing.Bounds.p
      (NameIdent.ofString "clamp_nonneg") argMinus3 20 20 = true := by
  decide +kernel

theorem clamp_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.Bounds.p "clamp_nonneg" Klean.Bounds.clampSpec.Pre :=
  preReached_of_check (noExt_sound S) argMinus3_sound clamp_check

end Klean.NonVacuity

namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec SafeCompCert.NameIdent

/-- Argument check for `slot_ok` called from `main` (`2, 4`). -/
def argSlot (_m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vint a :: (Val.Vint b :: []) =>
      decide (a = (Wrd.repr 32 2 : Wrd 32) ∧ b = (Wrd.repr 32 4 : Wrd 32))
  | _ => false

theorem argSlot_sound (m : Mem) (args : List Val) (h : argSlot m args = true) :
    ∃ x : Int × Int, Klean.Bounds.slotSpec.Pre m args x := by
  unfold argSlot at h
  split at h
  · rename_i a b
    rcases of_decide_eq_true h with ⟨h1, h2⟩
    refine ⟨(2, 4), ?_, ?_, ?_⟩
    · constructor <;> decide
    · constructor <;> decide
    · simp [h1, h2]
  · cases h

theorem slot_check :
    checkPreReachedId noExt Klean.Testing.Bounds.p
      (NameIdent.ofString "slot_ok") argSlot 50 50 = true := by
  decide +kernel

theorem slot_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.Bounds.p "slot_ok" Klean.Bounds.slotSpec.Pre :=
  preReached_of_check (noExt_sound S) argSlot_sound slot_check

end Klean.NonVacuity

namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec SafeCompCert.NameIdent

/-- Structural equality on `Val` (no `DecidableEq` instance in CompCert). -/
def valEq : Val → Val → Bool
  | .Vint a, .Vint b => a == b
  | .Vlong a, .Vlong b => a == b
  | .Vptr a1 o1, .Vptr a2 o2 => a1 == a2 && o1 == o2
  | .Vundef, .Vundef => true
  | .Vfloat a, .Vfloat b => a == b
  | .Vsingle a, .Vsingle b => a == b
  | _, _ => false

theorem valEq_eq {a b : Val} (h : valEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [valEq]

/-- Argument check for `mask_slot` called from `main` (`7, 15`). -/
def argMask (_m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vint a :: (Val.Vint b :: []) =>
      decide (a = (Wrd.repr 32 7 : Wrd 32) ∧ b = (Wrd.repr 32 15 : Wrd 32))
  | _ => false

theorem argMask_sound (m : Mem) (args : List Val) (h : argMask m args = true) :
    ∃ x : Int × Int, Klean.Bounds.maskSpec.Pre m args x := by
  unfold argMask at h
  split at h
  · rename_i a b
    rcases of_decide_eq_true h with ⟨h1, h2⟩
    refine ⟨(7, 15), ?_, ?_, ?_⟩
    · constructor <;> decide
    · constructor <;> decide
    · simp [h1, h2]
  · cases h

theorem mask_check :
    checkPreReachedId noExt Klean.Testing.Ring.p
      (NameIdent.ofString "mask_slot") argMask 50 50 = true := by
  decide +kernel

theorem mask_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.Ring.p "mask_slot" Klean.Bounds.maskSpec.Pre :=
  preReached_of_check (noExt_sound S) argMask_sound mask_check

end Klean.NonVacuity

namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec SafeCompCert.NameIdent

/-- Argument check for `bpf_ringbuf_round_up_hdr_len` from `main` (argument 8). -/
def argRound (_m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vint v :: [] => decide (v = (Wrd.repr 32 8 : Wrd 32))
  | _ => false

theorem argRound_sound (m : Mem) (args : List Val) (h : argRound m args = true) :
    ∃ x : Int, Klean.KernelHelpers.Round.roundSpec.Pre m args x := by
  unfold argRound at h
  split at h
  · rename_i a
    have hv : a = (Wrd.repr 32 8 : Wrd 32) := of_decide_eq_true h
    refine ⟨8, by constructor <;> decide, by simp [hv], rfl⟩
  · cases h

theorem round_check :
    checkPreReachedId noExt Klean.Testing.RingbufRound.p
      (NameIdent.ofString "bpf_ringbuf_round_up_hdr_len") argRound 50 50 = true := by
  decide +kernel

theorem round_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.RingbufRound.p "bpf_ringbuf_round_up_hdr_len"
      Klean.KernelHelpers.Round.roundSpec.Pre :=
  preReached_of_check (noExt_sound S) argRound_sound round_check

/-- Argument check for `bpf_dynptr_check_size` from `main` (argument 16). -/
def argDynptr (_m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vlong v :: [] => decide (v = (Wrd.repr 64 16 : Wrd 64))
  | _ => false

theorem argDynptr_sound (m : Mem) (args : List Val) (h : argDynptr m args = true) :
    ∃ x : Int, Klean.DynptrSize.smallSpec.Pre m args x := by
  unfold argDynptr at h
  split at h
  · rename_i a
    have hv : a = (Wrd.repr 64 16 : Wrd 64) := of_decide_eq_true h
    refine ⟨16, by constructor <;> decide, by simp [hv], rfl⟩
  · cases h

theorem dynptr_check :
    checkPreReachedId noExt Klean.Testing.DynptrSize.p
      (NameIdent.ofString "bpf_dynptr_check_size") argDynptr 50 50 = true := by
  decide +kernel

theorem dynptr_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.DynptrSize.p "bpf_dynptr_check_size"
      Klean.DynptrSize.smallSpec.Pre :=
  preReached_of_check (noExt_sound S) argDynptr_sound dynptr_check

end Klean.NonVacuity

namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec SafeCompCert.NameIdent

/-- Load check: the 64-bit load equals `Val.Vlong 15`. -/
def loadIs15 (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint64 m b o with
  | some v => valEq v (Val.Vlong 15)
  | none => false

theorem loadIs15_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIs15 m b o = true) : Mem.load .Mint64 m b o = some (Val.Vlong 15) := by
  unfold loadIs15 at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vlong 15 := valEq_eq h
    rw [hv, hv']
  · cases h

/-- Load check: the 32-bit load equals `Val.Vint 0`. -/
def loadIs0 (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint32 m b o with
  | some v => valEq v (Val.Vint 0)
  | none => false

theorem loadIs0_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIs0 m b o = true) : Mem.load .Mint32 m b o = some (Val.Vint 0) := by
  unfold loadIs0 at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vint 0 := valEq_eq h
    rw [hv, hv']
  · cases h

/-- Argument/memory check for `bpf_ringbuf_has_space` reached from `main`:
`rb = &rb_local`, positions `4, 0, 0`, `mask = 15`, `overwrite_mode = 0`. -/
def argSpace (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: Val.Vlong np :: Val.Vlong cp :: (Val.Vlong pp :: []) =>
      decide (np = (Wrd.repr 64 4 : Wrd 64) ∧ cp = 0 ∧ pp = 0) &&
        decide (b < m.nextblock) &&
        loadIs15 m b (Ptrofs.unsigned ofs) &&
        loadIs0 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
  | _ => false

theorem argSpace_sound (m : Mem) (args : List Val) (h : argSpace m args = true) :
    ∃ x : Int, Klean.RingbufSpace.spaceSpec.Pre m args x := by
  unfold argSpace at h
  split at h
  · rename_i b ofs np cp pp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hnp, hcp, hpp⟩, hb⟩, hmask⟩, hover⟩
    subst hnp; subst hcp; subst hpp
    exact ⟨1, b, ofs, rfl, hb, loadIs15_sound hmask, loadIs0_sound hover⟩
  · simp_all

theorem space_check :
    checkPreReachedId noExt Klean.Testing.RingbufSpace.p
      (NameIdent.ofString "bpf_ringbuf_has_space") argSpace 200 200 = true := by
  decide +kernel

theorem space_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.RingbufSpace.p "bpf_ringbuf_has_space"
      Klean.RingbufSpace.spaceSpec.Pre :=
  preReached_of_check (noExt_sound S) argSpace_sound space_check

end Klean.NonVacuity

namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec SafeCompCert.NameIdent

/-- Read one byte of the string at block 20 (string literal in the initial memory). -/
def byteAt (m : Mem) (o : Int) : Option Byte :=
  match Mem.loadbytes m 20 o 1 with
  | some [Memval.Byte c] => some c
  | _ => none

/-- Argument check for `str_len` reached from `main`: one pointer (block 20, offset
0) to the NUL-terminated literal `"abc"` (bytes 97, 98, 99, 0). -/
def argStr (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: [] =>
      decide (ofs = 0 && b = 20) &&
        (byteAt m 0 == some 97) && (byteAt m 1 == some 98) &&
        (byteAt m 2 == some 99) && (byteAt m 3 == some 0)
  | _ => false

theorem byteAt_eq {m : Mem} {o : Int} {c : Byte} (h : byteAt m o = some c) :
    Mem.loadbytes m 20 o 1 = some [Memval.Byte c] := by
  unfold byteAt at h
  split at h
  · rename_i hv
    simp only [Option.some.injEq] at h
    subst h
    exact hv
  · cases h

theorem argStr_sound (m : Mem) (args : List Val) (h : argStr m args = true) :
    ∃ x : Nat, Klean.Posix.strlenCallSpec.Pre m args x := by
  unfold argStr at h
  match args with
  | [] => simp at h
  | [Val.Vint _] => simp at h
  | [Val.Vlong _] => simp at h
  | [Val.Vfloat _] => simp at h
  | [Val.Vsingle _] => simp at h
  | [Val.Vundef] => simp at h
  | [Val.Vptr b ofs] =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hofs, hb'⟩, h1⟩, h2⟩, h3⟩, h4⟩
    subst hofs; subst hb'
    refine ⟨3, 20, 0, rfl, ?_⟩
    have l1 := byteAt_eq h1
    have l2 := byteAt_eq h2
    have l3 := byteAt_eq h3
    have l4 := byteAt_eq h4
    simp only [Ptrofs.unsigned, Wrd.unsigned]
    constructor
    · intro i hi
      have hsplit : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hsplit with rfl | rfl | rfl
      · exact ⟨97, by decide, by simpa using l1⟩
      · exact ⟨98, by decide, by simpa using l2⟩
      · exact ⟨99, by decide, by simpa using l3⟩
    · simpa using l4
  | _ :: _ :: _ => simp at h

theorem strlen_check :
    checkPreReachedId (libcExt 64) Klean.Testing.Posix.p
      (NameIdent.ofString "str_len") argStr 200 200 = true := by
  decide +kernel

theorem strlen_pre_reached (S : ExtSpec) (hS : HasStrlen S) :
    FunPreReached S Klean.Testing.Posix.p "str_len" Klean.Posix.strlenCallSpec.Pre :=
  preReached_of_check (libcExt_sound hS 64) argStr_sound strlen_check

end Klean.NonVacuity

namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec SafeCompCert.NameIdent

/-- Load check: the 32-bit load equals `Val.Vint 2147483648` (read-only bit). -/
def loadIsRdonly (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint32 m b o with
  | some v => valEq v (Val.Vint (Wrd.repr 32 2147483648))
  | none => false

theorem loadIsRdonly_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIsRdonly m b o = true) :
    Mem.load .Mint32 m b o = some (Val.Vint (Wrd.repr 32 2147483648)) := by
  unfold loadIsRdonly at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vint (Wrd.repr 32 2147483648) := valEq_eq h
    rw [hv, hv']
  · cases h

/-- Argument/memory check for `__bpf_dynptr_is_rdonly` reached from `main`:
`ptr = &p_local`, with `size = 0x80000000` at offset 8. -/
def argRdonly (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: [] =>
      decide (b < m.nextblock) &&
        loadIsRdonly m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
  | _ => false

theorem argRdonly_sound (m : Mem) (args : List Val) (h : argRdonly m args = true) :
    ∃ x : Int, Klean.DynptrRdonly.rdonlySpec.Pre m args x := by
  unfold argRdonly at h
  split at h
  · rename_i b ofs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hb, hsize⟩
    exact ⟨1, b, ofs, rfl, hb, loadIsRdonly_sound hsize⟩
  · simp_all

theorem rdonly_check :
    checkPreReachedId noExt Klean.Testing.DynptrRdonly.p
      (NameIdent.ofString "__bpf_dynptr_is_rdonly") argRdonly 200 200 = true := by
  decide +kernel

theorem rdonly_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.DynptrRdonly.p "__bpf_dynptr_is_rdonly"
      Klean.DynptrRdonly.rdonlySpec.Pre :=
  preReached_of_check (noExt_sound S) argRdonly_sound rdonly_check

end Klean.NonVacuity

namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec SafeCompCert.NameIdent

/-- Load check: the 32-bit load equals `Val.Vint 268435472` (type LOCAL, size 16). -/
def loadIsLocal (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint32 m b o with
  | some v => valEq v (Val.Vint (Wrd.repr 32 268435472))
  | none => false

theorem loadIsLocal_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIsLocal m b o = true) :
    Mem.load .Mint32 m b o = some (Val.Vint (Wrd.repr 32 268435472)) := by
  unfold loadIsLocal at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vint (Wrd.repr 32 268435472) := valEq_eq h
    rw [hv, hv']
  · cases h

/-- Argument/memory check for `__bpf_dynptr_size` reached from `main`:
`ptr = &p_local` with `size = 0x10000010` at offset 8. -/
def argSize (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: [] =>
      decide (b < m.nextblock) &&
        loadIsLocal m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
  | _ => false

theorem argSize_sound (m : Mem) (args : List Val) (h : argSize m args = true) :
    ∃ x : Int, Klean.DynptrSizeof.sizeSpec.Pre m args x := by
  unfold argSize at h
  split at h
  · rename_i b ofs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hb, hsize⟩
    exact ⟨1, b, ofs, rfl, hb, loadIsLocal_sound hsize⟩
  · simp_all

theorem size_check :
    checkPreReachedId noExt Klean.Testing.DynptrSizeof.p
      (NameIdent.ofString "__bpf_dynptr_size") argSize 200 200 = true := by
  decide +kernel

theorem size_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.DynptrSizeof.p "__bpf_dynptr_size"
      Klean.DynptrSizeof.sizeSpec.Pre :=
  preReached_of_check (noExt_sound S) argSize_sound size_check

end Klean.NonVacuity

namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec SafeCompCert.NameIdent

/-- Load check: the 32-bit load equals `Val.Vint 3`. -/
def loadIs3 (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint32 m b o with
  | some v => valEq v (Val.Vint (Wrd.repr 32 3))
  | none => false

theorem loadIs3_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIs3 m b o = true) : Mem.load .Mint32 m b o = some (Val.Vint (Wrd.repr 32 3)) := by
  unfold loadIs3 at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vint (Wrd.repr 32 3) := valEq_eq h
    rw [hv, hv']
  · cases h

/-- Argument/permission check for `bpf_dynptr_set_rdonly` reached from `main`:
`ptr = &p_local` with `size = 3` and a writable `size` field. -/
def argSetRdonly (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: [] =>
      decide (b < m.nextblock) &&
        loadIs3 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) &&
        (Mem.validAccess m .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
          .Writable)
  | _ => false

theorem argSetRdonly_sound (m : Mem) (args : List Val) (h : argSetRdonly m args = true) :
    ∃ x : Int, Klean.DynptrSet.rdonlySetSpec.Pre m args x := by
  unfold argSetRdonly at h
  split at h
  · rename_i b ofs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hb, hsize⟩, hva⟩
    exact ⟨1, b, ofs, rfl, hb, loadIs3_sound hsize, hva⟩
  · simp_all

theorem set_check :
    checkPreReachedId noExt Klean.Testing.DynptrSet.p
      (NameIdent.ofString "bpf_dynptr_set_rdonly") argSetRdonly 200 200 = true := by
  decide +kernel

theorem set_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.DynptrSet.p "bpf_dynptr_set_rdonly"
      Klean.DynptrSet.rdonlySetSpec.Pre :=
  preReached_of_check (noExt_sound S) argSetRdonly_sound set_check

end Klean.NonVacuity

namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec SafeCompCert.NameIdent

/-- Argument check for `bpf_dynptr_set_type` reached from `main`:
`ptr = &q_local` with `size = 3`, `type = 1`, writable `size` field. -/
def argSetType (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: (Val.Vint n :: []) =>
      decide (b < m.nextblock) && decide (n = (Wrd.repr 32 1 : Wrd 32)) &&
        loadIs3 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) &&
        (Mem.validAccess m .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)))
          .Writable)
  | _ => false

theorem argSetType_sound (m : Mem) (args : List Val) (h : argSetType m args = true) :
    ∃ x : Int, Klean.DynptrSet.typeSetSpec.Pre m args x := by
  unfold argSetType at h
  split at h
  · rename_i b ofs n
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hb, hn⟩, hsize⟩, hva⟩
    subst hn
    exact ⟨1, b, ofs, rfl, hb, loadIs3_sound hsize, hva⟩
  · simp_all

theorem setType_check :
    checkPreReachedId noExt Klean.Testing.DynptrSet.p
      (NameIdent.ofString "bpf_dynptr_set_type") argSetType 200 200 = true := by
  decide +kernel

theorem setType_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.DynptrSet.p "bpf_dynptr_set_type"
      Klean.DynptrSet.typeSetSpec.Pre :=
  preReached_of_check (noExt_sound S) argSetType_sound setType_check

end Klean.NonVacuity

namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec SafeCompCert.CsemDirect.WP SafeCompCert.NameIdent

/-- Load check: the 64-bit load equals `Val.Vlong 15`. -/
def loadIs15' (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint64 m b o with
  | some v => valEq v (Val.Vlong 15)
  | none => false

theorem loadIs15'_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIs15' m b o = true) : Mem.load .Mint64 m b o = some (Val.Vlong 15) := by
  unfold loadIs15' at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vlong 15 := valEq_eq h
    rw [hv, hv']
  · cases h

/-- Argument check for `ringbuf_total_data_sz` reached from `main`:
`rb = &rb_local` with `mask = 15`. -/
def argTotal (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: [] =>
      decide (b < m.nextblock) && loadIs15' m b (Ptrofs.unsigned ofs)
  | _ => false

theorem argTotal_sound (m : Mem) (args : List Val) (h : argTotal m args = true) :
    ∃ x : Int, Klean.RingbufTotal.totalSpec.Pre m args x := by
  unfold argTotal at h
  split at h
  · rename_i b ofs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hb, hmask⟩
    exact ⟨1, b, ofs, rfl, hb, loadIs15'_sound hmask⟩
  · simp_all

theorem total_check :
    checkPreReachedId noExt Klean.Testing.RingbufTotal.p
      (NameIdent.ofString "ringbuf_total_data_sz") argTotal 200 200 = true := by
  decide +kernel

theorem total_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.RingbufTotal.p "ringbuf_total_data_sz"
      Klean.RingbufTotal.totalSpec.Pre :=
  preReached_of_check (noExt_sound S) argTotal_sound total_check

end Klean.NonVacuity

namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec SafeCompCert.CsemDirect.WP SafeCompCert.NameIdent

/-- Argument check for `min_ul` reached from `main`: two `unsigned long`s
`a = 8`, `b = 4`. -/
def argMin (_m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vlong a :: (Val.Vlong b :: []) =>
      decide (a = (Wrd.repr 64 8 : Wrd 64) ∧ b = (Wrd.repr 64 4 : Wrd 64))
  | _ => false

theorem argMin_sound (m : Mem) (args : List Val) (h : argMin m args = true) :
    ∃ x : Int × Int, Klean.MinUl.minSpec.Pre m args x := by
  unfold argMin at h
  split at h
  · rename_i a b
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨ha, hb⟩
    subst ha; subst hb
    exact ⟨(8, 4), by constructor <;> decide, by constructor <;> decide, rfl⟩
  · simp_all

theorem min_check :
    checkPreReachedId noExt Klean.Testing.MinUl.p
      (NameIdent.ofString "min_ul") argMin 200 200 = true := by
  decide +kernel

theorem min_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.MinUl.p "min_ul"
      Klean.MinUl.minSpec.Pre :=
  preReached_of_check (noExt_sound S) argMin_sound min_check

end Klean.NonVacuity

namespace Klean.NonVacuity

open CompCert SafeCompCert SafeCompCert.CsemDirect SafeCompCert.CsemDirect.Exec SafeCompCert.CsemDirect.WP SafeCompCert.NameIdent

def loadIsIs0 (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint32 m b o with
  | some v => valEq v (Val.Vint 0)
  | none => false

theorem loadIsIs0_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIsIs0 m b o = true) : Mem.load .Mint32 m b o = some (Val.Vint 0) := by
  unfold loadIsIs0 at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vint 0 := valEq_eq h
    rw [hv, hv']
  · cases h

def loadIsL0 (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint64 m b o with
  | some v => valEq v (Val.Vlong 0)
  | none => false

theorem loadIsL0_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIsL0 m b o = true) : Mem.load .Mint64 m b o = some (Val.Vlong 0) := by
  unfold loadIsL0 at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vlong 0 := valEq_eq h
    rw [hv, hv']
  · cases h

def loadIsL12 (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint64 m b o with
  | some v => valEq v (Val.Vlong 12)
  | none => false

theorem loadIsL12_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIsL12 m b o = true) : Mem.load .Mint64 m b o = some (Val.Vlong 12) := by
  unfold loadIsL12 at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vlong 12 := valEq_eq h
    rw [hv, hv']
  · cases h

def argAvail (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: [] =>
      decide (b < m.nextblock) &&
        loadIsIs0 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) &&
        loadIsL0 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 16))) &&
        loadIsL12 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 24)))
  | _ => false

theorem argAvail_sound (m : Mem) (args : List Val) (h : argAvail m args = true) :
    ∃ x : Int, Klean.RingbufAvail.availSpec.Pre m args x := by
  unfold argAvail at h
  split at h
  · rename_i b ofs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hb, hov⟩, hcons⟩, hprod⟩
    exact ⟨1, b, ofs, rfl, hb, loadIsIs0_sound hov, loadIsL0_sound hcons,
      loadIsL12_sound hprod⟩
  · simp_all

theorem avail_check :
    checkPreReachedId noExt Klean.Testing.RingbufAvail.p
      (NameIdent.ofString "ringbuf_avail_data_sz") argAvail 400 400 = true := by
  decide +kernel

theorem avail_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.RingbufAvail.p "ringbuf_avail_data_sz"
      Klean.RingbufAvail.availSpec.Pre :=
  preReached_of_check (noExt_sound S) argAvail_sound avail_check

def loadIsIs1 (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint32 m b o with
  | some v => valEq v (Val.Vint 1)
  | none => false

theorem loadIsIs1_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIsIs1 m b o = true) : Mem.load .Mint32 m b o = some (Val.Vint 1) := by
  unfold loadIsIs1 at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vint 1 := valEq_eq h
    rw [hv, hv']
  · cases h

def loadIsL4 (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint64 m b o with
  | some v => valEq v (Val.Vlong 4)
  | none => false

theorem loadIsL4_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIsL4 m b o = true) : Mem.load .Mint64 m b o = some (Val.Vlong 4) := by
  unfold loadIsL4 at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vlong 4 := valEq_eq h
    rw [hv, hv']
  · cases h

def loadIsL8 (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint64 m b o with
  | some v => valEq v (Val.Vlong 8)
  | none => false

theorem loadIsL8_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIsL8 m b o = true) : Mem.load .Mint64 m b o = some (Val.Vlong 8) := by
  unfold loadIsL8 at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vlong 8 := valEq_eq h
    rw [hv, hv']
  · cases h

def argAvailOW (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: [] =>
      decide (b < m.nextblock) &&
        loadIsIs1 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) &&
        loadIsL4 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 16))) &&
        loadIsL12 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 24))) &&
        loadIsL8 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 32)))
  | _ => false

theorem argAvailOW_sound (m : Mem) (args : List Val) (h : argAvailOW m args = true) :
    ∃ x : Int, Klean.RingbufAvail.availSpecOW.Pre m args x := by
  unfold argAvailOW at h
  split at h
  · rename_i b ofs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hb, hov⟩, hcons⟩, hprod⟩, hover⟩
    exact ⟨0, b, ofs, rfl, hb, loadIsIs1_sound hov, loadIsL4_sound hcons,
      loadIsL12_sound hprod, loadIsL8_sound hover⟩
  · simp_all

theorem availOW_check :
    checkPreReachedId noExt Klean.Testing.RingbufAvail.p
      (NameIdent.ofString "ringbuf_avail_data_sz") argAvailOW 400 400 = true := by
  decide +kernel

theorem availOW_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.RingbufAvail.p "ringbuf_avail_data_sz"
      Klean.RingbufAvail.availSpecOW.Pre :=
  preReached_of_check (noExt_sound S) argAvailOW_sound availOW_check

def loadIsL15 (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint64 m b o with
  | some v => valEq v (Val.Vlong 15)
  | none => false

theorem loadIsL15_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIsL15 m b o = true) : Mem.load .Mint64 m b o = some (Val.Vlong 15) := by
  unfold loadIsL15 at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vlong 15 := valEq_eq h
    rw [hv, hv']
  · cases h

def argFit (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: Val.Vint sz :: [] =>
      decide (b < m.nextblock) && valEq (Val.Vint sz) (Val.Vint (Wrd.repr 32 8)) &&
        loadIsL15 m b (Ptrofs.unsigned ofs)
  | _ => false

theorem argFit_sound (m : Mem) (args : List Val) (h : argFit m args = true) :
    ∃ x : Int, Klean.RingbufAdd.fitSpec.Pre m args x := by
  unfold argFit at h
  split at h
  · rename_i b ofs sz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hb, hsz⟩, hm⟩
    have hsz' : Val.Vint sz = Val.Vint (Wrd.repr 32 8) := valEq_eq hsz
    injection hsz' with hsz''
    exact ⟨0, b, ofs, by simp [hsz''], hb, loadIsL15_sound hm⟩
  · simp_all

theorem fit_check :
    checkPreReachedId noExt Klean.Testing.RingbufAdd.p
      (NameIdent.ofString "ringbuf_add_record_sz") argFit 400 400 = true := by
  decide +kernel

theorem fit_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.RingbufAdd.p "ringbuf_add_record_sz"
      Klean.RingbufAdd.fitSpec.Pre :=
  preReached_of_check (noExt_sound S) argFit_sound fit_check

def argSetSize (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vint sz :: Val.Vlong nl :: [] =>
      valEq (Val.Vint sz) (Val.Vint (Wrd.repr 32 268435472)) &&
        valEq (Val.Vlong nl) (Val.Vlong (Wrd.repr 64 32))
  | _ => false

theorem argSetSize_sound (m : Mem) (args : List Val) (h : argSetSize m args = true) :
    ∃ x : Int, Klean.DynptrSetSize.setSizeSpec.Pre m args x := by
  unfold argSetSize at h
  split at h
  · rename_i sz nl
    simp only [Bool.and_eq_true] at h
    have h1 : Val.Vint sz = Val.Vint (Wrd.repr 32 268435472) := valEq_eq h.1
    have h2 : Val.Vlong nl = Val.Vlong (Wrd.repr 64 32) := valEq_eq h.2
    injection h1 with h1
    injection h2 with h2
    exact ⟨0, by simp [Klean.DynptrSetSize.setSizeSpec, h1, h2]⟩
  · simp_all

theorem setSize_check :
    checkPreReachedId noExt Klean.Testing.DynptrSetSize.p
      (NameIdent.ofString "bpf_dynptr_set_size_bits") argSetSize 400 400 = true := by
  decide +kernel

theorem setSize_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.DynptrSetSize.p "bpf_dynptr_set_size_bits"
      Klean.DynptrSetSize.setSizeSpec.Pre :=
  preReached_of_check (noExt_sound S) argSetSize_sound setSize_check

def argPgOff (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b o1 :: Val.Vptr b' o2 :: [] =>
      decide (b = b') && valEq (Val.Vptr b o1) (Val.Vptr b Ptrofs.zero) &&
        valEq (Val.Vptr b' o2) (Val.Vptr b (Ptrofs.repr 8192))
  | _ => false

theorem argPgOff_sound (m : Mem) (args : List Val) (h : argPgOff m args = true) :
    ∃ x : Int, Klean.RingbufPgOff.pgOffSpec.Pre m args x := by
  unfold argPgOff at h
  split at h
  · rename_i b o1 b' o2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hb, h1⟩, h2⟩
    subst hb
    have h1' : Val.Vptr b o1 = Val.Vptr b Ptrofs.zero := valEq_eq h1
    have h2' : Val.Vptr b o2 = Val.Vptr b (Ptrofs.repr 8192) := valEq_eq h2
    injection h1' with _ ho1
    injection h2' with _ ho2
    exact ⟨0, b, by simp [Klean.RingbufPgOff.pgOffSpec, ho1, ho2]⟩
  · simp_all

theorem pgOff_check :
    checkPreReachedId noExt Klean.Testing.RingbufPgOff.p
      (NameIdent.ofString "bpf_ringbuf_rec_pg_off") argPgOff 400 400 = true := by
  decide +kernel

theorem pgOff_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.RingbufPgOff.p "bpf_ringbuf_rec_pg_off"
      Klean.RingbufPgOff.pgOffSpec.Pre :=
  preReached_of_check (noExt_sound S) argPgOff_sound pgOff_check

def loadIsIs1adv (m : Mem) (b : Block) (o : Int) : Bool :=
  match Mem.load .Mint32 m b o with
  | some v => valEq v (Val.Vint 1)
  | none => false

theorem loadIsIs1adv_sound {m : Mem} {b : Block} {o : Int}
    (h : loadIsIs1adv m b o = true) : Mem.load .Mint32 m b o = some (Val.Vint 1) := by
  unfold loadIsIs1adv at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vint 1 := valEq_eq h
    rw [hv, hv']
  · cases h

def argAdv (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: Val.Vlong off :: [] =>
      decide (b < m.nextblock) && valEq (Val.Vlong off) (Val.Vlong (Wrd.repr 64 4)) &&
        loadIsIs1adv m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 12))) &&
        decide (Mem.validAccess m .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 12)))
          .Writable = true)
  | _ => false

theorem argAdv_sound (m : Mem) (args : List Val) (h : argAdv m args = true) :
    ∃ x : Int, Klean.DynptrAdv.advSpec.Pre m args x := by
  unfold argAdv at h
  split at h
  · rename_i b ofs off
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hb, hoff⟩, hload⟩, hva⟩
    have hoff' : Val.Vlong off = Val.Vlong (Wrd.repr 64 4) := valEq_eq hoff
    injection hoff' with hoff''
    exact ⟨0, b, ofs, by simp [Klean.DynptrAdv.advSpec, hoff''], hb,
      loadIsIs1adv_sound hload, hva⟩
  · simp_all

theorem adv_check :
    checkPreReachedId noExt Klean.Testing.DynptrAdv.p
      (NameIdent.ofString "bpf_dynptr_advance_offset_bits") argAdv 400 400 = true := by
  decide +kernel

theorem adv_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.DynptrAdv.p "bpf_dynptr_advance_offset_bits"
      Klean.DynptrAdv.advSpec.Pre :=
  preReached_of_check (noExt_sound S) argAdv_sound adv_check

def loadIsU32 (m : Mem) (b : Block) (o : Int) (x : Int) : Bool :=
  match Mem.load .Mint32 m b o with
  | some v => valEq v (Val.Vint (Wrd.repr 32 x))
  | none => false

theorem loadIsU32_sound {m : Mem} {b : Block} {o : Int} {x : Int}
    (h : loadIsU32 m b o x = true) : Mem.load .Mint32 m b o = some (Val.Vint (Wrd.repr 32 x)) := by
  unfold loadIsU32 at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vint (Wrd.repr 32 x) := valEq_eq h
    rw [hv, hv']
  · cases h

def argCommit (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: Val.Vint d :: [] =>
      decide (b < m.nextblock) && valEq (Val.Vint d) (Val.Vint (Wrd.repr 32 1)) &&
        loadIsU32 m b (Ptrofs.unsigned ofs) 2147483664 &&
        decide (Mem.validAccess m .Mint32 b (Ptrofs.unsigned ofs) .Writable = true)
  | _ => false

theorem argCommit_sound (m : Mem) (args : List Val) (h : argCommit m args = true) :
    ∃ x : Int, Klean.RingbufCommit.commitSpec.Pre m args x := by
  unfold argCommit at h
  split at h
  · rename_i b ofs d
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hb, hdv⟩, hlen⟩, hva⟩
    have hdv' : Val.Vint d = Val.Vint (Wrd.repr 32 1) := valEq_eq hdv
    injection hdv' with hdv''
    exact ⟨0, b, ofs, by simp [Klean.RingbufCommit.commitSpec, hdv''], hb,
      loadIsU32_sound hlen, hva⟩
  · simp_all

theorem commit_check :
    checkPreReachedId noExt Klean.Testing.RingbufCommit.p
      (NameIdent.ofString "bpf_ringbuf_commit_len") argCommit 400 400 = true := by
  decide +kernel

theorem commit_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.RingbufCommit.p "bpf_ringbuf_commit_len"
      Klean.RingbufCommit.commitSpec.Pre :=
  preReached_of_check (noExt_sound S) argCommit_sound commit_check

def loadIsU64 (m : Mem) (b : Block) (o : Int) (x : Int) : Bool :=
  match Mem.load .Mint64 m b o with
  | some v => valEq v (Val.Vlong (Wrd.repr 64 x))
  | none => false

theorem loadIsU64_sound {m : Mem} {b : Block} {o : Int} {x : Int}
    (h : loadIsU64 m b o x = true) : Mem.load .Mint64 m b o = some (Val.Vlong (Wrd.repr 64 x)) := by
  unfold loadIsU64 at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vlong (Wrd.repr 64 x) := valEq_eq h
    rw [hv, hv']
  · cases h

def argWake (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: Val.Vlong rec :: Val.Vlong fl :: [] =>
      decide (b < m.nextblock) && valEq (Val.Vlong rec) (Val.Vlong (Wrd.repr 64 4)) &&
        valEq (Val.Vlong fl) (Val.Vlong (Wrd.repr 64 0)) &&
        loadIsU64 m b (Ptrofs.unsigned ofs) 15 &&
        loadIsU64 m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) 4
  | _ => false

theorem argWake_sound (m : Mem) (args : List Val) (h : argWake m args = true) :
    ∃ x : Int, Klean.RingbufWakeup.wakeSpec.Pre m args x := by
  unfold argWake at h
  split at h
  · rename_i b ofs rec fl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hb, hrec⟩, hfl⟩, hmask⟩, hcons⟩
    have hrec' : Val.Vlong rec = Val.Vlong (Wrd.repr 64 4) := valEq_eq hrec
    have hfl' : Val.Vlong fl = Val.Vlong (Wrd.repr 64 0) := valEq_eq hfl
    injection hrec' with hrec''
    injection hfl' with hfl''
    exact ⟨0, b, ofs, by simp [Klean.RingbufWakeup.wakeSpec, hrec'', hfl''], hb,
      loadIsU64_sound hmask, loadIsU64_sound hcons⟩
  · simp_all

theorem wake_check :
    checkPreReachedId noExt Klean.Testing.RingbufWakeup.p
      (NameIdent.ofString "ringbuf_commit_wake") argWake 400 400 = true := by
  decide +kernel

theorem wake_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.RingbufWakeup.p "ringbuf_commit_wake"
      Klean.RingbufWakeup.wakeSpec.Pre :=
  preReached_of_check (noExt_sound S) argWake_sound wake_check

def loadIsU32b (m : Mem) (b : Block) (o x : Int) : Bool :=
  match Mem.load .Mint32 m b o with
  | some v => valEq v (Val.Vint (Wrd.repr 32 x))
  | none => false

theorem loadIsU32b_sound {m : Mem} {b : Block} {o x : Int}
    (h : loadIsU32b m b o x = true) : Mem.load .Mint32 m b o = some (Val.Vint (Wrd.repr 32 x)) := by
  unfold loadIsU32b at h
  split at h
  · rename_i v vv hv
    have hv' : vv = Val.Vint (Wrd.repr 32 x) := valEq_eq h
    rw [hv, hv']
  · cases h

def argHdrWrite (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vptr b ofs :: Val.Vint sz :: Val.Vint goff :: [] =>
      decide (b < m.nextblock) && valEq (Val.Vint sz) (Val.Vint (Wrd.repr 32 16)) &&
        valEq (Val.Vint goff) (Val.Vint (Wrd.repr 32 3)) &&
        loadIsU32b m b (Ptrofs.unsigned ofs) 0 &&
        loadIsU32b m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4))) 0 &&
        decide (Mem.validAccess m .Mint32 b (Ptrofs.unsigned ofs) .Writable = true) &&
        decide (Mem.validAccess m .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4)))
          .Writable = true) &&
        decide (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4)) = Ptrofs.unsigned ofs + 4)
  | _ => false

theorem argHdrWrite_sound (m : Mem) (args : List Val) (h : argHdrWrite m args = true) :
    ∃ x : Int, Klean.RingbufHdrWrite.hdrWriteSpec.Pre m args x := by
  unfold argHdrWrite at h
  split at h
  · rename_i b ofs sz goff
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hb, hsz⟩, hgoff⟩, hl0⟩, hl4⟩, hva0⟩, hva4⟩, hofs⟩
    have hsz' : Val.Vint sz = Val.Vint (Wrd.repr 32 16) := valEq_eq hsz
    have hgoff' : Val.Vint goff = Val.Vint (Wrd.repr 32 3) := valEq_eq hgoff
    injection hsz' with hsz''
    injection hgoff' with hgoff''
    exact ⟨0, b, ofs, by simp [Klean.RingbufHdrWrite.hdrWriteSpec, hsz'', hgoff''], hb,
      loadIsU32b_sound hl0, loadIsU32b_sound hl4, hva0, hva4, hofs⟩
  · simp_all

theorem hdrWrite_check :
    checkPreReachedId noExt Klean.Testing.RingbufHdrWrite.p
      (NameIdent.ofString "ringbuf_write_hdr") argHdrWrite 400 400 = true := by
  decide +kernel

theorem hdrWrite_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.RingbufHdrWrite.p "ringbuf_write_hdr"
      Klean.RingbufHdrWrite.hdrWriteSpec.Pre :=
  preReached_of_check (noExt_sound S) argHdrWrite_sound hdrWrite_check

def argHex (m : Mem) (args : List Val) : Bool :=
  match args with
  | Val.Vint c :: [] => valEq (Val.Vint c) (Val.Vint (Wrd.repr 32 55))
  | _ => false

theorem argHex_sound (m : Mem) (args : List Val) (h : argHex m args = true) :
    ∃ x : Int, Klean.HexDigit.decSpec.Pre m args x := by
  unfold argHex at h
  split at h
  · rename_i c
    have hc : Val.Vint c = Val.Vint (Wrd.repr 32 55) := valEq_eq h
    injection hc with hc'
    exact ⟨0, by simp [Klean.HexDigit.decSpec, hc']⟩
  · simp_all

theorem hex_check :
    checkPreReachedId noExt Klean.Testing.Hex.p
      (NameIdent.ofString "hex_digit") argHex 400 400 = true := by
  decide +kernel

theorem hex_pre_reached (S : ExtSpec) :
    FunPreReached S Klean.Testing.Hex.p "hex_digit"
      Klean.HexDigit.decSpec.Pre :=
  preReached_of_check (noExt_sound S) argHex_sound hex_check

end Klean.NonVacuity
