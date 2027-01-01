import Solver.Binary.Restore
import Solver.Binary.Save
import Solver.Core.Submachine

/-! Compose a checked register save with a later restore. The caller supplies
the intervening execution and preservation of the record, but need not
preserve any other data, the return slot, or the saved registers. -/
namespace Solver.Binary.Resume
open Solver.Core Solver.Machine.Arch.X86 _root_.X86

/-- The load order, instruction lengths and base registers may differ.
Match each register with its own offset, including the caller's SP. -/
def Compatible (l : Save.Layout) (fs : Save.Fields) (r : Restore.Record)
    (x : Restore.Adjustment) : Prop :=
  r.target = l.pc.off ∧ x.dst = .rax ∧ (GPR.rax :: r.slots.map Restore.Slot.dst).Nodup ∧
    (r.slots.map fun s => (s.dst, s.disp)).Perm
      ((GPR.rsp, l.sp.off) :: fs.map fun f => (f.1, f.2.off))

instance (l : Save.Layout) (fs : Save.Fields) (r : Restore.Record)
    (x : Restore.Adjustment) : Decidable (Compatible l fs r x) := by
  unfold Compatible
  infer_instance

/-- Compare the restore input with the state just after RET. Only the
quadwords in the record must agree, even for sparse or wrapping layouts. -/
def Preserved (l : Save.Layout) (fs : Save.Fields) (r : Restore.Record)
    (a b c : State) : Prop :=
  c.isa.regs.get r.base = a.isa.regs.get l.base ∧
    ∀ off ∈ l.offsets fs, let addr := a.isa.regs.get l.base + off
      c.isa.mem.readSize .q addr = b.isa.mem.readSize .q addr

structure Resumed (fs : Save.Fields) (x : Restore.Adjustment) (a b c z : State) : Prop where
  live : z.isa.stopped = false
  pc : z.isa.rip = b.isa.rip
  sp : z.isa.regs.get .rsp = b.isa.regs.get .rsp
  regs : ∀ f ∈ fs, z.isa.regs.get f.1 = a.isa.regs.get f.1
  value : z.isa.regs.get .rax = Restore.nonzero (c.isa.regs.get x.src)
  nonzero : z.isa.regs.get .rax ≠ 0
  memory : z.isa.mem = c.isa.mem

theorem resume {l : Save.Layout} {fs : Save.Fields} {r : Restore.Record}
    {x : Restore.Adjustment} {a b c z : State}
    (compat : Compatible l fs r x) (canon : canonical (Save.saved a) = true)
    (ret : Save.Returned l a b)
    (stored : ∀ w ∈ l.words fs a, b.isa.mem.readSize .q (a.isa.regs.get l.base + w.1) = w.2)
    (keep : Preserved l fs r a b c)
    (jump : Restore.Restored r c z (Restore.Plan.frame ⟨r, some x⟩ c)) :
    Resumed fs x a b c z := by
  obtain ⟨target, dst, free, perm⟩ := compat
  have read (off v : Val) (h : (off, v) ∈ l.words fs a) :
      Restore.word c r.base off = v := by
    have offsets : (l.words fs a).map Prod.fst = l.offsets fs := by
      simp [Save.Layout.words, Save.Layout.offsets, Function.comp_def]
    have mem : off ∈ l.offsets fs := offsets ▸ List.mem_map_of_mem (f := Prod.fst) h
    rw [Restore.word, Cpu.readMem, keep.1, keep.2 off mem]
    exact stored (off, v) h
  have load (d : GPR) (off : Val)
      (h : (d, off) ∈ (GPR.rsp, l.sp.off) :: fs.map fun f => (f.1, f.2.off)) :
      z.isa.regs.get d = Restore.word c r.base off := by
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp (perm.mem_iff.mpr h)
    cases eq
    exact jump.slots s hs
  have pc : Restore.word c r.base r.target = Save.saved a := by
    rw [target]
    exact read _ _ (List.mem_append_right _ (.tail _ (.head _)))
  have valid : canonical (Restore.word c r.base r.target) = true := by rw [pc]; exact canon
  have value : z.isa.regs.get .rax = Restore.nonzero (c.isa.regs.get x.src) := by
    simp only [jump.frame _ (List.nodup_cons.mp free).1, Restore.Plan.frame, dst]
    exact Regs.get_set_same ..
  refine ⟨by rw [jump.stopped, valid]; rfl, (jump.destination valid).trans (pc.trans ret.pc.symm),
    ?_, ?_, value, ?_, jump.memory⟩
  · rw [load .rsp l.sp.off (.head _), ret.sp]
    exact read _ _ (List.mem_append_right _ (.head _))
  · intro f h
    rw [load f.1 f.2.off (.tail _ (List.mem_map_of_mem (f := fun v => (v.1, v.2.off)) h))]
    exact read _ _ (List.mem_append_left _ (List.mem_map_of_mem
      (f := fun v => (v.2.off, a.isa.regs.get v.1)) h))
  · rw [value, Restore.nonzero]
    split
    · decide
    · assumption

open Solver.Machine.Image Artifact

private theorem includeCode {p : Platform} {small big : List Slice} (sub : small ⊆ big) :
    StepSubset (machine p (fromBytes small)) (machine p (fromBytes big)) := by
  rintro s l t ⟨i, op, ⟨sl, mem, pc, dec⟩, rest⟩
  exact ⟨i, op, ⟨sl, sub mem, pc, dec⟩, rest⟩

/-- Execute both fragments on one byte machine. The caller may supply
additional instruction boundaries for the intervening trace. No reachability
claim is made about the second entry. -/
def Runs (pc : Nat) (xs : Control.Body) (l : Save.Layout) (fs : Save.Fields)
    (dest : Nat) (ys : Control.Body) (r : Restore.Record) (x : Restore.Adjustment)
    (m : PhysicalMemory) : Prop :=
  let code := layout pc xs ++ layout dest ys
  ∀ (p : Platform) (extra : List Slice)
      (s : MachineState (platform p)), s.memory = m → ∀ (i : CpuId),
      let M := machine p (fromBytes (code ++ extra))
      let a : State := (s.cpus i).arch
      a.isa.rip.toNat = pc → a.isa.stopped = false →
      Save.Protected l fs a → canonical (Save.saved a) = true →
      ∃ t, Steps M s (List.replicate (fs.length + 6) .tau) t ∧
        let b : State := (t.cpus i).arch
        Save.Returned l a b ∧
        (∀ w ∈ l.words fs a, b.isa.mem.readSize .q (a.isa.regs.get l.base + w.1) = w.2) ∧
        ∀ tr u, Steps M t tr u →
          let c : State := (u.cpus i).arch
          c.isa.rip.toNat = dest → c.isa.stopped = false → Preserved l fs r a b c →
          let tail := List.replicate (Restore.Plan.ops ⟨r, some x⟩).length Label.tau
          ∃ v, Steps M u tail v ∧
            Steps M s (List.replicate (fs.length + 6) .tau ++ tr ++ tail) v ∧
            Resumed fs x a b c (v.cpus i).arch

theorem runs {pc dest xs ys l fs r x m}
    (first : Save.Runs pc xs l fs m) (last : Restore.Runs dest ys ⟨r, some x⟩)
    (bound : Bound (layout dest ys) m) (compat : Compatible l fs r x) :
    Runs pc xs l fs dest ys r x m := by
  intro p extra s init i M a start live safe canon
  obtain ⟨t, run, ret, stored, _⟩ := first p s init i start live safe canon
  have beginRun : Steps M s _ t := Steps.of_subset (includeCode
    ((List.subset_append_left _ _).trans (List.subset_append_left _ _))) run
  refine ⟨t, beginRun, ret, stored, ?_⟩
  intro tr u middle c atDest active keep tail
  have path := beginRun.trans middle
  have mem : u.memory = m := by
    refine Steps.invariant_induction (Inv := fun v => v.memory = m) ?_ path init
    exact fun _ _ _ h step => (text_preserved step).trans h
  obtain ⟨v, run', jump⟩ := last p u (mem.symm ▸ bound) i atDest active
  have endRun : Steps M u tail v := Steps.of_subset (includeCode
    ((List.subset_append_right _ _).trans (List.subset_append_left _ _))) run'
  exact ⟨v, endRun, path.trans endRun, resume compat canon ret stored keep jump⟩

def Linked (file : File) (pc : Nat) (xs : Control.Body) (l : Save.Layout) (fs : Save.Fields)
    (dest : Nat) (ys : Control.Body) (r : Restore.Record) (x : Restore.Adjustment) : Prop :=
  let code := layout pc xs ++ layout dest ys
  Compatible l fs r x ∧
  ∃ img, parse file.bytes false = some img ∧
    (∀ before, Bound code (load img before)) ∧
    ∀ before, Runs pc xs l fs dest ys r x (load img before)

theorem linked {file : File} {pc dest : Nat} {xs ys : Control.Body} {l : Save.Layout}
    {fs : Save.Fields} {r : Restore.Record} {x : Restore.Adjustment}
    (save : Save.Linked file pc xs l fs)
    (restore : Restore.Linked file dest ys ⟨r, some x⟩)
    (compat : Compatible l fs r x) : Linked file pc xs l fs dest ys r x := by
  obtain ⟨_, img, parsed, bound, first⟩ := save
  obtain ⟨⟨im, parsed', bound'⟩, last⟩ := restore
  have eq := Option.some.inj (parsed.symm.trans parsed')
  subst im
  refine ⟨compat, img, parsed, fun before sl h =>
    (List.mem_append.mp h).elim (bound before sl) (bound' before sl), ?_⟩
  exact fun before => runs (first before) last (bound' before) compat

end Solver.Binary.Resume
