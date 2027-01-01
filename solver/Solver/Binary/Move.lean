import Solver.Binary.ForwardCopy

/-! Follow the unsigned overlap test in one executable window to the
checked forward copy in another window of the same loaded image. -/
namespace Solver.Binary.Transfer.Move
open Solver.Core Solver.Machine.Arch.X86 _root_.X86 Overlap
open Forward (addr)

def cost (a : State) :=
  if (src a).toNat ≤ (dst a).toNat ∧ (dst a).toNat < (src a).toNat + count a
  then count a + 12 else 4 + Forward.cost (dst a).toNat (count a)

/-- There is no ordering or disjointness premise on the two buffers. -/
theorem execute {g : Graph} (l : Overlap.Layout) (f : Forward.Layout) (i : CpuId) (a : State)
    (hit : chain a.isa.rip l.ops ⊆ g) (dest : f.graph (l.target a.isa.rip) ⊆ g)
    (target : canonical (l.target a.isa.rip) = true) (valid : f.valid (l.target a.isa.rip) = true)
    (live : a.isa.stopped = false) (df : a.isa.flags.df = false)
    (boundD : (dst a).toNat + count a ≤ 2^64) (boundS : (src a).toNat + count a ≤ 2^64)
    (slot : Protected a) (canon : canonical (saved a) = true) :
    ∃ z, Path g i a (List.replicate (cost a) .tau) z ∧ Forward.Returned a z := by
  unfold cost
  split
  · next h =>
    obtain ⟨z, path, post⟩ := backward l i a hit live h boundD slot canon
    exact ⟨z, path, post.copied, post.live, post.pc, post.sp, post.value, post.clear, post.empty,
      fun r ax cx di si _ sp => post.regs r ax cx di si sp⟩
  · next h =>
    obtain ⟨b, path, jump⟩ := forward l i a hit live h boundS target
    have di : dst b = dst a := jump.regs .rdi (by decide)
    have si : src b = src a := jump.regs .rsi (by decide)
    have cnt : count b = count a := congrArg BitVec.toNat (jump.regs .rdx (by decide))
    have sp := jump.regs .rsp (by decide)
    have savedEq : saved b = saved a := by
      simp only [saved, Cpu.readMem, jump.memory, sp]
    have safe : Forward.Safe .copy (dst b).toNat (src b).toNat (count b) := by
      rw [di, si, cnt]
      exact ⟨boundD, fun _ => ⟨boundS, by omega⟩⟩
    have keep : Protected b := by
      unfold Protected
      rw [sp, di, cnt]
      exact slot
    obtain ⟨z, tail, post⟩ := Forward.execute (g := g) f i b
      (by rwa [jump.pc]) (by rwa [jump.pc]) jump.live (jump.df.trans df) safe keep
      (by rwa [savedEq])
    have run := path.append tail
    rw [List.replicate_append_replicate, di, cnt] at run
    refine ⟨z, run, ?_, post.live, post.pc.trans savedEq, post.sp.trans (congrArg (· + 8) sp),
      post.value.trans di, post.clear, post.empty, fun r ax cx hd hs dx rsp =>
        (post.regs r ax cx hd hs dx rsp).trans (jump.regs r ax)⟩
    simpa only [di, si, cnt, jump.memory] using post.copied

open Solver.Machine.Image Artifact

def Linked (file : File) (pc : Nat) (xs : Chunks) (target : Nat) (ys : Chunks) : Prop :=
  let code := layout pc xs ++ layout target ys
  ∃ img, parse file.bytes false = some img ∧
    (∀ before, Bound code (load img before)) ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before → ∀ (i : CpuId),
      let a : State := (s.cpus i).arch
      a.isa.rip.toNat = pc → a.isa.stopped = false → a.isa.flags.df = false →
      (dst a).toNat + count a ≤ 2^64 → (src a).toNat + count a ≤ 2^64 →
      Protected a → canonical (saved a) = true →
      ∃ t, Steps (machine p (fromBytes code)) s (List.replicate (cost a) .tau) t ∧
        Forward.Returned a (t.cpus i).arch

theorem linked {file : File} {pc target : Nat} {xs ys : Chunks}
    {l : Overlap.Layout} {f : Forward.Layout}
    (dispatch : Overlap.Linked file pc l xs) (copy : Forward.LinkedCopy file target f ys)
    (edge : l.target (addr pc) = addr target) (canonicalPC : canonical (addr target) = true) :
    Linked file pc xs target ys := by
  obtain ⟨decoded, img, parsed, bound, _⟩ := dispatch
  obtain ⟨decoded', valid, img', parsed', bound', _⟩ := copy
  have eq := Option.some.inj (parsed.symm.trans parsed')
  subst img'
  let g := chain (addr pc) l.ops ++ f.graph (addr target)
  have liftBoth : lift (layout pc xs ++ layout target ys) = some g := by
    unfold lift at *
    rw [List.mapM_append, decoded, decoded']
    rfl
  have both : ∀ before, Bound (layout pc xs ++ layout target ys) (load img before) := by
    intro before s h
    exact (List.mem_append.mp h).elim (bound before s) (bound' before s)
  refine ⟨img, parsed, both, ?_⟩
  intro before p s loadEq i a start live df fitsD fitsS slot canon
  have rip : a.isa.rip = addr pc := by simp [addr, ← start]
  obtain ⟨z, path, result⟩ := execute (g := g) l f i a
    (by rw [rip]; exact List.subset_append_left _ _)
    (by rw [rip, edge]; exact List.subset_append_right _ _)
    (by rwa [rip, edge]) (by rwa [rip, edge]) live df fitsD fitsS slot canon
  obtain ⟨t, run, exitEq⟩ := path.steps liftBoth s (loadEq.symm ▸ both before) rfl
  exact ⟨t, run, exitEq.symm ▸ result⟩

end Solver.Binary.Transfer.Move
