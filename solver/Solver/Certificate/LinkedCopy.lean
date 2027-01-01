import Solver.Binary.Move
import Solver.Certificate.LinkedImage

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
