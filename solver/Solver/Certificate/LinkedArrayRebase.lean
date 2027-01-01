import Solver.Certificate.LinkedArrayMemory

/-! Two complete import installations of one client and provider pair at two
checked provider placements, each with its own write order. -/
namespace Solver.Certificate.LinkedArray
open Solver.Binary Solver.Binary.Artifact Solver.Binary.Import Solver.Machine.Image
open Solver.EndToEnd Solver.EndToEnd.LinkedBlock X86

/-- The initial store of one placement after installing its rows in `order`. -/
def placed (c p : Image) (bias : Nat) (prior : Mem) (order : List Row) : Mem :=
  install (LinkedPointer.store (joined c p bias) prior) (BitVec.ofNat 64 bias) order

variable {client provider : File} {c p : Image} {bias alt : Nat} {rows : List Row}
  {text : Mapping} {array : Symbol} {targets : List Symbol}

private theorem preservedMemory (cert : Fetched client provider c p bias rows)
    (prior : Mem) {order : List Row} (perm : rows.Perm order) :
    MemoryPreserved c p bias rows prior (placed c p bias prior order) := by
  refine memoryPreserved cert prior _ fun w hw => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
  exact List.mem_map_of_mem (perm.mem_iff.mpr hr)

/-- The pointer read through one import slot is the provider address plus the
placement, as a natural number and not only modulo `2^64`. -/
private theorem pointer (cert : Fetched client provider c p bias rows)
    (prior : Mem) {order : List Row} (perm : rows.Perm order) {r : Row} (hr : r ∈ rows) :
    ((placed c p bias prior order).readSize .q (BitVec.ofNat 64 r.site)).toNat = r.pc + bias := by
  obtain ⟨text, proof⟩ := cert.witness r hr
  obtain ⟨img, parsed, valid, member, lo, hi, _⟩ := proof.2.2
  have : img = p := Option.some.inj (parsed.symm.trans cert.library)
  subst img
  have target : { text.segment provider with base := (text.segment provider).base + bias } ∈
      (joined c p bias).segments :=
    List.mem_append_right _ (List.mem_map_of_mem member)
  obtain ⟨bounds, _⟩ := Bool.and_eq_true_iff.mp cert.layout
  have limit := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp bounds _ target)).2
  change text.base + bias + text.size ≤ 2^64 at limit
  have size := valid.2
  rw [placed, (cert.slots.2 _ _ order perm r hr).2, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_comm]

/-- Agreement between two complete installations. Pointers differ by exactly
the difference of the placements, without wrapping. Fetches through import and
dispatch slots see the same bytes. Client bytes outside the slots and all
provider bytes, including zero fill, are equal at corresponding addresses.
Memory outside the two images is not compared, and the choice of placement
remains external. -/
structure Rebased (client provider : File) (c p : Image) (bias alt : Nat)
    (text : Mapping) (array : Symbol) (targets : List Symbol) (rows : List Row) : Prop where
  base : JointFetch client provider c p bias text array targets rows
  other : JointFetch client provider c p alt text array targets rows
  pointers : ∀ (prior prior' : Mem) (order order' : List Row),
    rows.Perm order → rows.Perm order' → ∀ r ∈ rows,
    let q := (placed c p bias prior order).readSize .q (BitVec.ofNat 64 r.site)
    let q' := (placed c p alt prior' order').readSize .q (BitVec.ofNat 64 r.site)
    q.toNat = r.pc + bias ∧ q'.toNat = r.pc + alt ∧ q.toNat + alt = q'.toNat + bias
  imported : ∀ r ∈ rows, ∀ text, Receipt client provider text r →
    ∀ (prior prior' : Mem) (order order' : List Row),
    rows.Perm order → rows.Perm order' → ∀ off n : Nat, off + n ≤ max 1 r.size →
    let m := placed c p bias prior order
    let m' := placed c p alt prior' order'
    Solver.Isa.Jit.Expansion.X64.fetch m
        (m.readSize .q (BitVec.ofNat 64 r.site) + BitVec.ofNat 64 off) n =
      Solver.Isa.Jit.Expansion.X64.fetch m'
        (m'.readSize .q (BitVec.ofNat 64 r.site) + BitVec.ofNat 64 off) n
  dispatched : ∀ (prior prior' : Mem) (order order' : List Row),
    rows.Perm order → rows.Perm order' → ∀ i (h : i < targets.length),
    let m := placed c p bias prior order
    let m' := placed c p alt prior' order'
    let pc := (layout array.addr targets.length).load (mirror m) i
    let pc' := (layout array.addr targets.length).load (mirror m') i
    pc = pc' ∧ ∀ off n : Nat, off + n ≤ targets[i].size →
      Solver.Isa.Jit.Expansion.X64.fetch m (BitVec.ofNat 64 pc + BitVec.ofNat 64 off) n =
        Solver.Isa.Jit.Expansion.X64.fetch m' (BitVec.ofNat 64 pc' + BitVec.ofNat 64 off) n
  clientBytes : ∀ (prior prior' : Mem) (order order' : List Row),
    rows.Perm order → rows.Perm order' → ∀ g ∈ c.segments, ∀ a, g.covers a = true →
    OutsideSlots rows a →
    mirror (placed c p bias prior order) (UInt64.ofNat a) =
      mirror (placed c p alt prior' order') (UInt64.ofNat a)
  providerBytes : ∀ (prior prior' : Mem) (order order' : List Row),
    rows.Perm order → rows.Perm order' → ∀ g ∈ p.segments, ∀ a, g.covers a = true →
    mirror (placed c p bias prior order) (UInt64.ofNat (a + bias)) =
      mirror (placed c p alt prior' order') (UInt64.ofNat (a + alt))

/-- The second placement needs only its own layout check. Parsing, slot
admission, import receipts and client code facts carry over. -/
theorem rebased (joint : JointFetch client provider c p bias text array targets rows)
    (ok : Solver.Machine.Image.check (joined c p alt) = true) :
    Rebased client provider c p bias alt text array targets rows := by
  have second : JointFetch client provider c p alt text array targets rows :=
    jointFetch (fetched joint.imports.consumer joint.imports.library ok joint.imports.slots)
      joint.clientCode
  refine ⟨joint, second, ?_, ?_, ?_, ?_, ?_⟩
  · intro prior prior' order order' perm perm' r hr
    have h := pointer joint.imports prior perm hr
    have h' := pointer second.imports prior' perm' hr
    dsimp only
    exact ⟨h, h', by omega⟩
  · intro r hr text proof prior prior' order order' perm perm' off n range
    exact (joint.imports.fetch r hr text proof prior order perm off n range).trans
      (second.imports.fetch r hr text proof prior' order' perm' off n range).symm
  · intro prior prior' order order' perm perm' i h
    obtain ⟨pc, code⟩ := joint.dispatch prior order perm i h
    obtain ⟨pc', code'⟩ := second.dispatch prior' order' perm' i h
    exact ⟨pc.trans pc'.symm, fun off n range =>
      (code off n range).trans (code' off n range).symm⟩
  · intro prior prior' order order' perm perm' g hg a cov away
    exact ((preservedMemory joint.imports prior perm).client g hg a cov away).trans
      ((preservedMemory second.imports prior' perm').client g hg a cov away).symm
  · intro prior prior' order order' perm perm' g hg a cov
    exact ((preservedMemory joint.imports prior perm).provider g hg a cov).trans
      ((preservedMemory second.imports prior' perm').provider g hg a cov).symm

end Solver.Certificate.LinkedArray
