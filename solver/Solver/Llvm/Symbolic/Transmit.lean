import Solver.Llvm.Symbolic.Ram
import Solver.Machine.DMA.Transmit

/-!
Symbolic producers of scatter/gather buffers. Check the transmitted bytes
at return and issue the reads in order. Completion can interleave with
other CPUs and devices. The implementation of the device and the address
and binary bindings are external obligations.
-/
namespace Klean.Llvm.Symbolic.Transmit
open Solver.Core Solver.Machine Effect Effect.Hardware DMA.Transmit

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}
  {s : System p d} {fuel : Nat} {io : Option (Ram.Samples d)}

theorem projection (p : Platform) (d : DeviceSpec) (b : Binding) :
    Projects (base := platform p) (d := d) (Hardware.machine p d b) := by
  suffices ∀ (x : Transfer) (v : UInt8) (s : System p d) l (t : System p d),
      DMA.Transmit.Ready (base := platform p) (d := d) x v s → Interleave p d b s l t →
      Progress (base := platform p) (d := d) x v s l t from
    fun {_ _ _ _ _} h step => this _ _ _ _ _ h step
  intro x v s l t h step
  cases step with
  | hardware hw => exact step_progress h hw
  | cpu cpu _ cpuStep =>
    cases cpuStep with
    | tau | ret =>
      exact ⟨fun _ => ⟨h.unique, h.pending, h.read, h.readers, h.byte, h.clean⟩, by simp [done]⟩
    | vis _ _ _ _ _ _ _ _ handled =>
      rcases handled.refines with hw | ⟨rfl, why, rfl⟩
      · obtain ⟨keep, hit⟩ := step_progress h hw
        refine ⟨fun quiet => ?_, hit⟩
        have r := keep quiet
        exact ⟨r.unique, r.pending, r.read, r.readers, r.byte, r.clean⟩
      · exact ⟨fun _ => ⟨h.unique, h.pending, h.read, h.readers, h.byte, h.clean⟩, by simp [done]⟩

abbrev Packet := List (Transfer × UInt8)

/-- The expected bytes may depend on arbitrary inputs and freeze choices.
Never infer definedness from agreement with a physical representation. -/
def payload (mem : PhysicalMemory) (marks : Region) (xs : Packet) : Bool :=
  xs.all fun (x, v) => !marks x.pa && mem x.pa == v

def Produces (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) (fuel : Nat)
    (s : System p d) (xs : Packet) (post : Ram.Post p d)
    (io : Option (Ram.Samples d) := none) : Prop :=
  Ram.Returns p d b c fuel s (fun path t result =>
    post path t result ∧ payload t.memory t.memorySys.poison xs = true ∧
    (pin d t.devices t.iommu (xs.map Prod.fst)).isSome = true) io

variable {xs : Packet} {post : Ram.Post p d}

def Delivered (p : Platform) (d : DeviceSpec) (b : Binding) (s : System p d)
    (tr : Trace) (xs : Packet) : Prop :=
  ∀ x v, (x, v) ∈ xs → Observed (base := platform p) (d := d) (Hardware.machine p d b) s tr x v

/-- One checked producer path followed by successful DMA submissions.
For every realized continuation passing the per-byte checks, the device
observes each promised byte at its first matching completion. This does
not assert that hardware is obliged to schedule any completion. -/
theorem machine_path (uniq : DMA.Drain.Unique s.iommu.outstanding)
    (cert : Produces p d b c fuel s xs post io) :
    ∃ path t result u, Steps (Hardware.machine p d b) s path t ∧
      (t.cpus c).control = .halted result ∧ post path t result ∧
      Steps (Hardware.machine p d b) t (issues (xs.map Prod.fst)) u ∧
      u.iommu.outstanding = (xs.map Prod.fst).reverse ++ s.iommu.outstanding ∧
      (∀ x ∈ xs.map Prod.fst, x.payload = none) ∧
      ∀ tr, xs.all (fun pair => check u.iommu.outstanding tr pair.1) = true →
        Delivered p d b u tr xs := by
  obtain ⟨path, t, result, run, _, same, halt, spec, bytes, valid⟩ := Ram.machine_path cert
  obtain ⟨next, pinned⟩ := Option.isSome_iff_exists.mp valid
  obtain ⟨issue, queue, reads⟩ := pin_sound (base := platform p) (d := d) (s := t) pinned
  have steps := hardware_steps (p := p) (d := d) b issue
  have unique := DMA.Drain.unique_reachable (queue_projection p d b) uniq
    ⟨_, run.trans steps⟩
  refine ⟨path, t, result, _, run, halt, spec, steps, queue.trans (by rw [same]), reads, ?_⟩
  intro tr checked x v mem
  have pair := List.all_eq_true.mp bytes (x, v) mem
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at pair
  exact check_sound (projection p d b) unique (List.all_eq_true.mp checked _ mem) pair.2 pair.1

/-- From an empty queue, each permutation has a witness even if all
translation caches are flushed between submission and completion. -/
theorem bank_path {cfg : DeviceConfig} {s : System p cfg.spec} {post : Ram.Post p cfg.spec}
    {io : Option (Ram.Samples cfg.spec)} (empty : s.iommu.outstanding = [])
    (cert : Produces p cfg.spec b c fuel s xs post io) (order : List Transfer)
    (perm : (xs.map Prod.fst).Perm order) :
    ∃ path t result u z, Steps (Hardware.machine p cfg.spec b) s path t ∧
      (t.cpus c).control = .halted result ∧ post path t result ∧
      Steps (Hardware.machine p cfg.spec b) t (issues (xs.map Prod.fst)) u ∧
      Steps (Hardware.machine p cfg.spec b)
        (DMA.flushAll (base := platform p) (d := cfg.spec) u) (order.map done) z ∧
      Steps (Hardware.machine p cfg.spec b) u (.tau :: order.map done) z ∧
      Delivered p cfg.spec b u (.tau :: order.map done) xs ∧ z.iommu.outstanding = [] := by
  obtain ⟨path, t, result, u, run, halt, spec, issue, queue, reads, delivered⟩ :=
    machine_path (by simp [DMA.Drain.Unique, DMA.Drain.multiplicity, empty]) cert
  rw [empty, List.append_nil] at queue
  have reorder := (List.Perm.of_eq queue).trans (List.reverse_perm _)
  have pending := reorder.trans perm
  obtain ⟨z, schedule, drained⟩ := bank_schedule (base := platform p) (cfg := cfg)
    (s := DMA.flushAll (base := platform p) (d := cfg.spec) u) pending
  refine ⟨path, t, result, u, z, run, halt, spec, issue, hardware_steps b schedule,
    .step (.hardware (.flushCaches _)) (hardware_steps b schedule), delivered _ ?_, drained⟩
  apply List.all_eq_true.mpr
  intro pair mem
  exact check_schedule (fun y hy => reads y (reorder.mem_iff.mp hy)) pending
    (reorder.mem_iff.mpr (List.mem_map.mpr ⟨pair, mem, rfl⟩))

/-- Use an actual completion window for reclamation. Checking the selected
reads alone does not release other pins or CPU references. The isolation
guarantee starts at this release, with no claim about earlier frees. -/
theorem reclaim {init : System p d} (empty : init.iommu.outstanding = [])
    (reach : Reachable (Hardware.machine p d b) init s)
    (cert : Produces p d b c fuel s xs post io) (r : Region) :
    ∃ path t result u, Steps (Hardware.machine p d b) s path t ∧
      post path t result ∧ Steps (Hardware.machine p d b) t (issues (xs.map Prod.fst)) u ∧
      ∀ tr a, Steps (Hardware.machine p d b) u tr a →
        xs.all (fun pair => check u.iommu.outstanding tr pair.1) = true →
        DMA.Drain.check r u.iommu.outstanding tr = true →
        (∀ cpu, (a.memorySys.refs cpu).any r = false) →
        Delivered p d b u tr xs ∧
        ∃ z, Steps (Hardware.machine p d b) s
            (path ++ issues (xs.map Prod.fst) ++ tr ++ [.tau, .tau, .tau]) z ∧
          DMA.Free (base := platform p) (d := d) z r ∧
          ∀ rest y, Steps (Hardware.machine p d b) z rest y →
            DMA.Isolated (base := platform p) (d := d) y r ∧
            (∀ l ∈ rest, DMA.Avoids r l) ∧
            ∀ pa, r pa = true → y.memory pa = z.memory pa ∧
              y.memorySys.poison pa = z.memorySys.poison pa := by
  have uniq := DMA.Drain.unique_reachable (queue_projection p d b)
    (by simp [DMA.Drain.Unique, DMA.Drain.multiplicity, empty]) reach
  obtain ⟨path, t, result, u, run, _, spec, issue, _, _, delivered⟩ := machine_path uniq cert
  refine ⟨path, t, result, u, run, spec, issue, ?_⟩
  intro tr a window checked drain refs
  obtain ⟨z, release, free, safe⟩ := teardown_trace (p := p) (d := d) b a r
    (drained_of_check window drain refs)
  refine ⟨delivered tr checked, z, ((run.trans issue).trans window).trans release, free, ?_⟩
  intro rest y after
  obtain ⟨isolated, avoids, bytes⟩ := safe rest y after
  have start := (safe [] z (.refl _)).1
  exact ⟨isolated, avoids, fun pa hp =>
    ⟨bytes pa hp, isolated_marks_trace start after pa hp⟩⟩

macro "llvm_transmit" : tactic => `(tactic|
  (unfold Produces
   llvm_ram
   all_goals try simp only [payload, List.all_cons, List.all_nil, Bool.and_eq_true,
     Bool.not_eq_true', beq_iff_eq]
   repeat' first | apply And.intro | rfl
   all_goals try dsimp +zetaDelta only [Effect.setControl, DMA.store]
   all_goals try simp (disch := omega) [DMA.writeLE, DMA.mark,
     Nat.toUInt64, Nat.mod_eq_of_lt, maskU, Word, Bits, Ty.bits, typeSize,
     layout, layoutAux, tyDepth, BitVec.toNat_xor, BitVec.toNat_or, BitVec.toNat_and]
   all_goals try rfl
   all_goals try simp [evalBinop, signedOf, Scalar.concrete, entryState, Rt.arrive,
     Rt.bindResult, Rt.set, maskU, Word, Bits, Nat.toUInt8] at *
   all_goals first | rfl | (apply congrArg UInt8.ofNat; (repeat' split at *) <;> omega) | omega | skip))

end Klean.Llvm.Symbolic.Transmit
