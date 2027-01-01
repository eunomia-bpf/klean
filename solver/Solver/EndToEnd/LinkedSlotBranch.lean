import Solver.EndToEnd.LinkedGraph
import Solver.EndToEnd.LinkedPrefix

/-! A pointer slot dispatches to a read-only scalar prefix which ends before a
conditional branch. The slot keeps its initial value through the prefix and
through either outcome of that one branch. Nothing after the branch runs. -/
namespace Solver.EndToEnd.LinkedSlotBranch
open Solver.Core Solver.Binary.Artifact Solver.Machine.Image Solver.Isa.Jit X86
open Solver.EndToEnd.LinkedBlock
open Solver.EndToEnd.LinkedPointer (pointer stable store start)
open Solver.Isa.Jit.Expansion.X64 (fetch)

structure Row where
  slot : Nat
  entry : LinkedPrefix.Row
  fall : Nat
  taken : Nat

/-- The same decoder supplies the proposed addresses and checks both RIPs. -/
def destinations (pc : Val) (next : Bytes) : Option (Nat × Nat) :=
  let fall := pc + BitVec.ofNat 64 next.length
  match LinkedGraph.decodeNode next with
  | some (.branch _ d) =>
    if canonical fall && canonical (fall + d) then some (fall.toNat, (fall + d).toNat)
    else none
  | _ => none

def branch (r : Row) : Bool :=
  destinations r.entry.endpoint r.entry.next == some (r.fall, r.taken)

def inspect (f : File) (data text : Mapping) (r : Row) : Bool :=
  decide (data.base ≤ r.slot ∧ r.slot+8 ≤ data.base+data.len) &&
  LinkedTable.unsigned (f.slice (data.off + (r.slot-data.base)) 8) == r.entry.pc &&
  r.entry.body.head? == some LinkedPointer.landing &&
  LinkedPrefix.inspect f text r.entry && branch r

private theorem branch_spec {r : Row} (h : branch r = true) :
    let fall := r.entry.endpoint + BitVec.ofNat 64 r.entry.next.length
    ∃ cc d, LinkedGraph.decodeNode r.entry.next = some (.branch cc d) ∧
      canonical (fall + d) = true ∧ fall.toNat = r.fall ∧ (fall + d).toNat = r.taken := by
  simp only [branch, beq_iff_eq, destinations] at h
  split at h <;> try contradiction
  next cc d dec =>
    split at h <;> try contradiction
    next valid =>
      exact ⟨cc, d, dec, (Bool.and_eq_true_iff.mp valid).2, Prod.mk.inj (Option.some.inj h)⟩

variable {p : Platform}

private theorem jcc_step {cc : Cc} {d : Val} {n : Nat} {c : Cpu} (live : c.stopped = false)
    (canon : canonical (c.rip + BitVec.ofNat 64 n + d) = true) :
    let t := X86.step ⟨.jcc cc d, n⟩ c
    t.mem = c.mem ∧ (t.rip = c.rip + BitVec.ofNat 64 n ∨
      t.rip = c.rip + BitVec.ofNat 64 n + d) := by
  have lock : (Op.jcc cc d).lockIllegal = false := rfl
  simp only [X86.step, live, lock, Bool.false_eq_true, ite_false]
  split
  · simp only [Cpu.setRipChecked, canon, ite_true]
    exact ⟨trivial, .inr trivial⟩
  · exact ⟨rfl, .inl rfl⟩

/-- The prefix keeps the slot at every reachable cut. The branch is a second
stage on the graph machine, started from the prefix's final CPU state. -/
def Runs (m : Mem) (r : Row) (s : State p) (i : CpuId) : Prop :=
  let x := r.entry
  let a := start m r.slot s i x.body
  let g : LinkedGraph.Table := [(x.endpoint, x.next)]
  let once : Val → LinkedGraph.Node → Bool := fun _ _ => true
  let tr := List.replicate x.body.length Label.tau
  ContractSatisfied (machine p i true) a (stable p r.slot x.pc) ∧
  ∃ t, Steps (machine p i true) a tr t ∧ Steps (machine p i false) a tr t ∧
    (cpu t i).rip = x.endpoint ∧
    ∃ cc d u, LinkedGraph.decodeNode x.next = some (.branch cc d) ∧
      (x.endpoint + BitVec.ofNat 64 x.next.length).toNat = r.fall ∧
      (x.endpoint + BitVec.ofNat 64 x.next.length + d).toNat = r.taken ∧
      let b := install t i (cpu t i) [x.next]
      (∀ l v, (LinkedGraph.machine p i g true once).step b l v ↔ l = .tau ∧ v = u) ∧
      (LinkedGraph.machine p i g false once).step b .tau u ∧
      u.memory = a.memory ∧ (pointer r.slot).load u.memory 0 = x.pc ∧
      ((cpu u i).rip.toNat = r.fall ∨ (cpu u i).rip.toNat = r.taken)

private theorem runs {m : Mem} {r : Row} (s : State p) (i : CpuId)
    (target : (pointer r.slot).load (mirror m) 0 = r.entry.pc)
    (ck : r.entry.body.all LinkedPrefix.linear = true) (cond : branch r = true)
    (bytes : (fetch (mirror m) r.entry.pc (r.entry.body.flatten ++ r.entry.next).length).map
      UInt8.toBitVec = r.entry.body.flatten ++ r.entry.next) :
    Runs m r s i := by
  let x := r.entry
  let a := start m r.slot s i x.body
  have ready : LinkedPrefix.Ready i x.endpoint x.next a := by
    simp only [LinkedPrefix.Ready, a, start, cpu_install, code_install, target]
    refine ⟨rfl, rfl, ck, BitVec.ofNat_add .. |>.symm, ?_⟩
    rw [LinkedPointer.fetch_mirror]; exact bytes
  have loadedMemory : a.memory = mirror m := by simp only [a, start, install]
  have held : (pointer r.slot).load a.memory 0 = x.pc := by
    rw [loadedMemory]; exact target
  have frame (u : State p) (l : Label) (v : State p)
      (good : LinkedPrefix.Ready i x.endpoint x.next u) (step : (machine p i true).step u l v) :
      LinkedPrefix.Ready i x.endpoint x.next v ∧ v.memory = u.memory := by
    have ne : code u i ≠ [] := fun h => by simp [machine, h] at step
    obtain ⟨_, det, _, next, _, same, _⟩ := LinkedPrefix.advance good ne
    obtain ⟨_, rfl⟩ := (det l v).mp step
    exact ⟨next, same⟩
  have run := complete_of_tail (M := machine p i true)
    (inv := fun u => LinkedPrefix.Ready i x.endpoint x.next u ∧ u.memory = a.memory)
    ⟨ready, rfl⟩ (fun u good more => by
      obtain ⟨t, det, _, next, _, same, tail⟩ := LinkedPrefix.advance good.1 more
      exact ⟨t, (det _ _).mpr ⟨rfl, rfl⟩, ⟨next, same.trans good.2⟩, tail⟩)
  rw [show code a i = x.body from code_install ..] at run
  obtain ⟨t, path, done⟩ := run
  obtain ⟨_, lifted, final, rfl⟩ := Solver.Binary.replay_steps
    (LinkedPrefix.simulation p i x.endpoint x.next) path (s₂ := a) ⟨ready, rfl⟩
  have kept : t.memory = a.memory := by
    have all : ∀ {u v : State p} {tr : Trace}, Steps (machine p i true) u tr v →
        LinkedPrefix.Ready i x.endpoint x.next u → v.memory = u.memory := by
      intro u v tr h
      induction h with
      | refl => exact fun _ => rfl
      | step edge _ ih =>
        intro good
        obtain ⟨next, eq⟩ := frame _ _ _ good edge
        exact (ih next).trans eq
    exact all path ready
  obtain ⟨ram, live, _, rip, hit⟩ := final
  simp only [done, List.flatten_nil, List.length_nil, List.nil_append] at rip hit
  replace rip : (cpu t i).rip = x.endpoint := by
    simpa only [BitVec.add_zero] using rip
  refine ⟨LinkedPointer.stable_of_frame (M := machine p i true)
    (LinkedPrefix.Ready i x.endpoint x.next) ready held frame, t, path, lifted, rip, ?_⟩
  obtain ⟨cc, d, dec, canon, fall, taken⟩ := branch_spec cond
  let b := install t i (cpu t i) [x.next]
  let c := X86.step ⟨.jcc cc d, x.next.length⟩ (cpu t i)
  obtain ⟨mem, out⟩ := jcc_step (cc := cc) (d := d) (n := x.next.length) live (by rw [rip]; exact canon)
  have here : fetch (cpu t i).mem x.endpoint x.next.length = x.next := by rw [← rip]; exact hit
  have pick (y : Bytes) : (x.endpoint, y) ∈ [(x.endpoint, x.next)] ↔ y = x.next := by simp
  have memory : (install b i c []).memory = a.memory := by
    change mirror c.mem = a.memory
    rw [mem, ← ram]; exact kept
  have same : cpu b i = cpu t i := cpu_install ..
  have dec : LinkedGraph.decodeNode x.next = some (.branch cc d) := dec
  have at_ : ((cpu b i).rip, x.next) ∈ [(x.endpoint, x.next)] := by rw [same, rip]; simp
  refine ⟨cc, d, install b i c [], dec, fall, taken, fun l v => ⟨?_, ?_⟩, ?_, memory,
    by rw [memory]; exact held, ?_⟩
  · rintro ⟨rfl, _, y, found, run⟩
    rw [same, rip, pick] at found
    subst y
    simp only [cpu_install, rip, here, dec, ite_true] at run
    exact ⟨rfl, run⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, by simp, x.next, at_, ?_⟩
    simp only [b, cpu_install, rip, here, dec, ite_true]
    rfl
  · refine ⟨rfl, by simp, x.next, at_, ?_⟩
    simp only [b, cpu_install, rip, dec, Bool.false_eq_true, ite_false, ite_true]
    rfl
  · rw [cpu_install, ← fall, ← taken]
    exact out.imp (fun h => by rw [h, rip]) (fun h => by rw [h, rip])

def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  parse f.bytes false = some img ∧
  f.function r.entry.table r.entry.symbol r.entry.pc r.entry.extent = true ∧
  (r.entry.body.flatten ++ r.entry.next).length ≤ r.entry.extent ∧
  ∀ prior, let m := store img prior
    Loaded img (mirror m) ∧ (pointer r.slot).load (mirror m) 0 = r.entry.pc ∧
    ∀ (p : Platform) (s : State p) (i : CpuId), Runs m r s i

theorem replay {f : File} {img : Image} {data text : Mapping} {r : Row}
    (parsed : parse f.bytes false = some img)
    {exec : Bool} (dv : data.ok f) (dm : data.segment f exec ∈ img.segments)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : inspect f data text r = true) : Receipt f img r := by
  simp only [inspect, LinkedPrefix.inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨dl, dh⟩, addr⟩, _⟩,
    ⟨⟨⟨⟨⟨⟨lo, hi, fit⟩, sym⟩, eq⟩, ck⟩, _⟩, _⟩⟩, cond⟩ := ok
  refine ⟨parsed, sym, fit, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  have target : (pointer r.slot).load (mirror (store img prior)) 0 = r.entry.pc := by
    change LinkedTable.unsigned (Solver.Machine.Image.fetch _ r.slot 8) = r.entry.pc
    rw [fetch_slice dv dm loaded dl dh, addr]
  refine ⟨loaded, target, fun _ s i => runs s i target ck cond ?_⟩
  have bound := Nat.le_trans (Nat.add_le_add_left fit r.entry.pc) hi
  rw [fetch_slice tv tm loaded lo bound, eq]

end Solver.EndToEnd.LinkedSlotBranch
