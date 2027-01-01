import Solver.Certificate.Execution
import Solver.EndToEnd.Transport

/-! Couple the transaction to the device-ordered memory fragment for the
descriptor field. Other data are outside this footprint. Internal byte stores
implement one field write, with arbitrary silent propagation between actions.
Control labels retain the representative values of the footprint projection. -/
namespace Solver.Machine.Transaction.Publication
open Solver.Core Solver.EndToEnd

/-- Keep the transaction state intact as control of the byte semantics.
The projection restores the CPU and device components of its snapshot. -/
def base : Platform := { platform with
  ArchState := Unit, ControlState := State, DeviceState := Unit,
  IrqState := Unit, IommuState := Unit, BusState := Unit }
abbrev target := Memory.platform base .device
abbrev World := MachineState target

variable (b : Binding) (regs : Registers) (p : Program) (payload : PhysicalMemory)

def start (ram : PhysicalMemory) : World where
  cpus _ := ⟨(), initial p, (), ()⟩
  memory := ram
  memorySys := Memory.empty ram (fun _ _ => false)
  devices _ := ()
  irq := ()
  iommu := ()
  bus := ()

def control (s : World) : State := (s.cpus b.cpu).control

private def attach (s : World) (x : State) : World :=
  { s with cpus := fun c => { s.cpus c with control := x } }

def forget (s : World) : Snapshot := encode (control b s)

def bytes : List PhysAddr :=
  (List.range b.descriptorWidth).map fun i => b.descriptor + i.toUInt64

def stores : List PhysAddr → World → World
  | [], s => s
  | a :: rest, s => Memory.issue (P := base) (m := .device) (stores rest s)
      b.cpu a (payload a)

theorem stores_trace (xs : List PhysAddr) (s : World) :
    Steps (Memory.semantics base .device) s
      (xs.reverse.map fun a => Label.vis (.memWrite b.cpu .normal a 1 (payload a).toUInt64 .none))
      (stores b payload xs s) := by
  induction xs with
  | nil => exact .refl _
  | cons a tail ih =>
    rw [List.reverse_cons, List.map_append]
    exact ih.trans (.single (Memory.Step.store (P := base) (m := .device) (c := b.cpu)
      (dom := .normal) (o := .none) _ trivial trivial a (payload a) (by simp)))

private inductive Change where
  | write | fence | other

private def change : Action → Change
  | .run _ .write => .write
  | .run _ .release => .fence
  | _ => .other

private def effect (s : World) : Change → World → Prop
  | .write, t => t = stores b payload (bytes b) s
  | .fence, t => Memory.Step base .device s (.vis (.fence b.cpu .dmaWmb)) t
  | .other, t => t = s

def machine : MachineSemantics target where
  step s l t := ∃ a x, (a, x) ∈ choices p (control b s) ∧ l = a.label b regs ∧
    ∃ n u v, Steps (Memory.semantics base .device) s (List.replicate n .tau) u ∧
      effect b payload u (change a) v ∧ t = attach v x

theorem projection :
    PreservesSteps (forget b) (machine b regs p payload) (execution b regs p) := by
  rintro s l t ⟨a, x, choice, rfl, _, _, _, _, _, rfl⟩
  exact choice_step b regs p choice

def allocation : Allocation target where
  reclaimed s := (region b).reclaimed (forget b s)
  overlaps := (region b).overlaps

variable (ram : PhysicalMemory)

theorem safe {n : Nat} (ok : check p n = true) :
    noAccessAfterFree (machine b regs p payload) (start p ram) (allocation b) := by
  have proj := projection b regs p payload
  refine proj.discharge (init := start p ram) (name := "retired allocation") (deps := []) (rest := [])
    (c := retirement (execution b regs p) (forget b (start p ram)) (region b)) ?_ ?_ trivial
  · intro h s hr freed l t step
    have post := h.1.reachPost s hr freed [l] _ (Steps.single (proj step))
    have clean := post.2 l (by simp)
    cases l with
    | tau => exact clean
    | vis e => cases e <;> exact clean
  · exact fun _ => retirement_satisfied _ _ _ _ _ ok
      ⟨implementation b regs p, device_spec b regs p, trivial⟩

private def flags (x y : State) : Change → Prop
  | .write => y.written = true ∧ y.visible = false
  | .fence => y.written = x.written ∧ (y.visible = true → x.written = true)
  | .other => y.written = x.written ∧ y.visible = x.visible

private theorem choice_flags {a : Action} {x y : State}
    (h : (a, y) ∈ choices p x) : flags x y (change a) := by
  rcases List.mem_append.mp h with sw | hw
  · have run (op : Op) (irq : Bool) (z : State)
        (w : z.written = x.written) (v : z.visible = x.visible) :
        flags x (execute p irq z op) (change (.run irq op)) := by
      cases op <;> simp [flags, change, execute, w, v] <;> grind
    cases hi : x.irq with
    | cons op rest =>
      simp [cpu, hi] at sw
      grind
    | nil =>
      cases hc : x.code with
      | nil => simp [hi, hc] at sw
      | cons op rest =>
        simp [cpu, hi, hc] at sw
        grind
  · obtain ⟨z, hz, eq⟩ := List.mem_map.mp hw
    cases eq
    suffices keep : y.written = x.written ∧ y.visible = x.visible by
      split <;> exact keep
    unfold device at hz
    rcases List.mem_append.mp hz with ack | advance
    · split at ack
      · obtain rfl := List.mem_singleton.mp ack
        split <;> exact ⟨rfl, rfl⟩
      · contradiction
    · split at advance <;> try contradiction
      all_goals try split at advance
      all_goals try contradiction
      all_goals obtain rfl := List.mem_singleton.mp advance
      all_goals exact ⟨rfl, rfl⟩

private def key (addr : PhysAddr) : Memory.Publication.Target :=
  ⟨b.cpu, addr, (payload addr).toUInt64, b.dev, b.bar + regs.ring.offset⟩

private def invariant (x : State) (s : World) (addr : PhysAddr) : Prop :=
  (x.written = true → Memory.Publication.Inv (P := base) (key b regs payload addr) s .pending) ∧
  (x.visible = true → Memory.Publication.Visible (P := base) (key b regs payload addr) s)

private theorem silent {x : State} {s t : World} {addr : PhysAddr} {n : Nat}
    (steps : Steps (Memory.semantics base .device) s (List.replicate n .tau) t)
    (h : invariant b regs payload x s addr) : invariant b regs payload x t addr := by
  induction n generalizing s with
  | zero => cases steps; exact h
  | succ n ih =>
    rw [List.replicate_succ] at steps
    cases steps with
    | step first rest =>
      apply ih rest
      exact ⟨fun w => Memory.Publication.memory_step first (h.1 w),
        fun v => Memory.Publication.memory_step (ph := .ready)
          (k := key b regs payload addr) first (h.2 v)⟩

private theorem stored (s : World) (xs : List PhysAddr) (a : PhysAddr) (ha : a ∈ xs) :
    let t := stores b payload xs s
    t.memory a = payload a ∧ a ∈ t.memorySys.dirty b.cpu := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : a = x
    · simp [stores, Memory.issue, Memory.commit, Memory.put, eq]
    · have old := ih (by simpa [eq] using ha)
      simpa [stores, Memory.issue, Memory.commit, Memory.put, eq] using old

private theorem preserve {x y : State} {s t : World} {addr : PhysAddr} {c : Change}
    (mem : addr ∈ bytes b) (h : invariant b regs payload x s addr)
    (f : flags x y c) (step : effect b payload s c t) :
    invariant b regs payload y (attach t y) addr := by
  cases c with
  | write =>
    obtain rfl := step
    obtain ⟨value, dirty⟩ := stored b payload s _ addr mem
    exact ⟨fun _ => ⟨congrArg UInt8.toUInt64 value, .inl dirty⟩,
      fun v => False.elim (by simp [f.2] at v)⟩
  | fence =>
    unfold effect at step
    have ready := fun v => Memory.Publication.memory_step step (h.1 (f.2 v))
    simp [Memory.Publication.update, Memory.Publication.project, key,
      Memory.Publication.advance] at ready
    cases step
    exact ⟨fun w => h.1 (f.1.symm.trans w), ready⟩
  | other =>
    obtain rfl := step
    exact ⟨fun w => h.1 (f.1.symm.trans w), fun v => h.2 (f.2.symm.trans v)⟩

private theorem reachable_inv {s : World}
    (hr : Reachable (machine b regs p payload) (start p ram) s)
    (i : Nat) (hi : i < b.descriptorWidth) :
    invariant b regs payload (control b s) s (b.descriptor + i.toUInt64) := by
  let addr := b.descriptor + i.toUInt64
  have mem : addr ∈ bytes b := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  refine Reachable.invariant_induction (Inv := fun u =>
    invariant b regs payload (control b u) u addr) ?_ ?_ s hr
  · exact ⟨by intro h; contradiction, by intro h; contradiction⟩
  · rintro u _ v h ⟨a, y, choice, rfl, n, w, z, steps, e, rfl⟩
    exact preserve b regs payload mem (silent b regs payload steps h)
      (choice_flags p choice) e

/-- At every matching fetch, all bytes of the field in the device view
agree with the supplied data. Include any silent propagation inside the
fetch action, up to the point where the device samples the bytes. -/
theorem fetch {n : Nat} (ok : check p n = true) {s t : World}
    (hr : Reachable (machine b regs p payload) (start p ram) s)
    (hs : (machine b regs p payload).step s
      (.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)) t)
    {k : Nat} {u : World}
    (wait : Steps (Memory.semantics base .device) s (List.replicate k .tau) u)
    (i : Nat) (hi : i < b.descriptorWidth) :
    let addr := b.descriptor + i.toUInt64
    Memory.dmaView (P := base) (m := .device) u addr = payload addr := by
  have inv := silent b regs payload wait (reachable_inv b regs p payload ram hr i hi)
  have proj := projection b regs p payload
  have visible := fetch_visible b regs p ok (proj.reaches hr) (proj hs)
  obtain ⟨same, view⟩ := inv.2 visible
  exact view.trans (UInt8.toUInt64_inj.mp same)

/-- Drain by repeated publication. A real fence step is then enabled,
even with pending writes from other CPUs. -/
private theorem drain (s : World) (fifo : s.memorySys.stores b.cpu = []) :
    ∃ n t, Steps (Memory.semantics base .device) s (List.replicate n .tau) t ∧
      Memory.fenceReady t.memorySys b.cpu .dmaWmb := by
  generalize he : s.memorySys.dirty b.cpu = xs
  induction xs generalizing s with
  | nil => exact ⟨0, s, .refl _, fifo, he⟩
  | cons a tail ih =>
    let u : World := { s with memorySys := { s.memorySys with
      dirty := Memory.put s.memorySys.dirty b.cpu tail
      visible := Memory.put s.memorySys.visible a (s.memory a) } }
    obtain ⟨n, t, steps, ready⟩ := ih u fifo (by simp [u, Memory.put])
    refine ⟨n + 1, t, ?_, ready⟩
    rw [List.replicate_succ]
    exact .step (Memory.Step.publish (pre := []) s rfl he) steps

private theorem queues (xs : List PhysAddr) (s : World) :
    (stores b payload xs s).memorySys.stores = s.memorySys.stores ∧
    (stores b payload xs s).memorySys.visible = s.memorySys.visible := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ih

private theorem progress (s : World) (c : Change) (fifo : s.memorySys.stores b.cpu = []) :
    ∃ n u v, Steps (Memory.semantics base .device) s (List.replicate n .tau) u ∧
      effect b payload u c v ∧ v.memorySys.stores b.cpu = [] ∧
      (c ≠ .fence → v.memorySys.visible = s.memorySys.visible) := by
  cases c with
  | other => exact ⟨0, s, s, .refl _, rfl, fifo, fun _ => rfl⟩
  | write =>
    have q := queues b payload (bytes b) s
    exact ⟨0, s, _, .refl _, rfl, by rw [q.1, fifo], fun _ => q.2⟩
  | fence =>
    obtain ⟨n, t, path, ready⟩ := drain b s fifo
    exact ⟨n, t, t, path, Memory.Step.fence t trivial ready, ready.1,
      fun ne => False.elim (ne rfl)⟩

/-- Every checked schedule lifts. Choose no propagation except when the
CPU actually needs to drain. This also witnesses the stale schedule. -/
private theorem lift {actions : List Action} {goal : State → Bool} {s : World}
    (fifo : s.memorySys.stores b.cpu = [])
    (ok : follows p goal actions (control b s) = true) :
    ∃ t, Steps (machine b regs p payload) s (actions.map (Action.label b regs)) t ∧
      goal (control b t) = true ∧
      ((∀ a ∈ actions, change a ≠ .fence) →
        t.memorySys.visible = s.memorySys.visible) := by
  induction actions generalizing s with
  | nil => exact ⟨s, .refl _, ok, fun _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨⟨act, x⟩, choice, pass⟩ := List.any_eq_true.mp ok
    obtain ⟨eq, more⟩ := Bool.and_eq_true_iff.mp pass
    obtain rfl := of_decide_eq_true eq
    obtain ⟨n, u, v, run, eff, clean, same⟩ := progress b payload s (change act) fifo
    obtain ⟨t, path, done, view⟩ := ih (s := attach v x) clean more
    refine ⟨t, .step ⟨act, x, choice, rfl, n, u, v, run, eff, rfl⟩ path, done, ?_⟩
    intro noFence
    exact (view fun z hz => noFence z (List.mem_cons_of_mem act hz)).trans
      (same (noFence act (by simp)))

theorem complete (ok : completeCycle p = true) :
    ∃ t, Steps (machine b regs p payload) (start p ram)
      ((throughRaise p ++ afterRaise p).map (Action.label b regs)) t ∧
      (control b t).served = true ∧ (control b t).freed = true := by
  unfold completeCycle at ok
  -- Use one continuous schedule, carrying the updated queues across IRQ raise.
  have join {xs ys : List Action} {x : State} {test goal : State → Bool}
      (h : follows p (fun y => test y && follows p goal ys y) xs x = true) :
      follows p goal (xs ++ ys) x = true := by
    induction xs generalizing x with
    | nil => exact (Bool.and_eq_true_iff.mp h).2
    | cons a rest ih =>
      obtain ⟨⟨act, y⟩, mem, pass⟩ := List.any_eq_true.mp h
      obtain ⟨eq, more⟩ := Bool.and_eq_true_iff.mp pass
      exact List.any_eq_true.mpr ⟨(act, y), mem, Bool.and_eq_true_iff.mpr ⟨eq, ih more⟩⟩
  obtain ⟨t, steps, done, _⟩ := lift b regs p payload (s := start p ram) rfl (join ok)
  exact ⟨t, steps, Bool.and_eq_true_iff.mp done⟩

def submit : List Action :=
  ((p.foreground.takeWhile (· != Op.ring)) ++ [Op.ring]).map (.run false)

def staleCheck : Bool :=
  (submit p).all (fun a => match change a with | .fence => false | _ => true) &&
  follows p (fun x => x.written && x.published && x.bus == .posted) (submit p) (initial p)

theorem stale (ok : staleCheck p = true) :
    ∃ s t, Reachable (machine b regs p payload) (start p ram) s ∧
      (machine b regs p payload).step s
        (.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)) t ∧
      Memory.dmaView (P := base) (m := .device) s = ram ∧
      Memory.dmaView (P := base) (m := .device) t = ram ∧
      ∀ i : Nat, i < b.descriptorWidth →
        s.memory (b.descriptor + i.toUInt64) = payload (b.descriptor + i.toUInt64) := by
  obtain ⟨none, run⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s, path, done, same⟩ := lift b regs p payload (s := start p ram) rfl run
  have posted : (control b s).bus = .posted := beq_iff_eq.mp (Bool.and_eq_true_iff.mp done).2
  let x := control b s
  let y := { x with bus := Bus.outstanding, dmaFault := x.dmaFault || x.freed || !x.visible }
  have choice : (.advance .posted, y) ∈ choices p x := by
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨y, ?_, ?_⟩
    · simp [device, y, x, posted]
    · simp [y, x, posted]
  have old : s.memorySys.visible = ram := by
    apply same
    intro a mem eq
    have test := List.all_eq_true.mp none a mem
    simp [eq] at test
  refine ⟨s, attach s y, ⟨_, path⟩,
    ⟨.advance .posted, y, choice, rfl, 0, s, s, .refl _, rfl, rfl⟩, old, old, ?_⟩
  intro i hi
  have inv := reachable_inv b regs p payload ram ⟨_, path⟩ i hi
  have w := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp done).1).1
  exact UInt8.toUInt64_inj.mp (inv.1 w).1

/-- Fetch the submitted request but delay its completion until teardown.
A reset acknowledgement, if present, is taken before continuing. -/
def delay : List Action :=
  submit p ++ [.advance .posted] ++
    ((p.foreground.dropWhile (· != .ring)).drop 1).flatMap fun op =>
      [Action.run false op] ++ if op == .reset then [.ack] else []

def lateCheck : Bool :=
  follows p (fun x => x.freed && x.bus == .outstanding) (delay p) (initial p)

theorem late (ok : lateCheck p = true) :
    ¬ noAccessAfterFree (machine b regs p payload) (start p ram) (allocation b) := by
  obtain ⟨s, path, done, _⟩ := lift b regs p payload (s := start p ram) rfl ok
  obtain ⟨freed, bus⟩ := Bool.and_eq_true_iff.mp done
  have pending : (control b s).bus = .outstanding := beq_iff_eq.mp bus
  let x := control b s
  let y := { x with bus := Bus.completed, dmaFault := x.dmaFault || x.freed }
  have choice : (.advance .outstanding, y) ∈ choices p x := by
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨y, ?_, ?_⟩
    · simp [device, y, x, pending]
    · simp [y, x, pending]
  intro safe
  apply safe s ⟨_, path⟩ freed (.vis (.dmaWrite b.dev b.iova b.pa b.width)) (attach s y)
  · exact ⟨.advance .outstanding, y, choice, rfl, 0, s, s, .refl _, rfl, rfl⟩
  · exact ⟨Nat.lt_add_of_pos_right b.positive, Nat.lt_add_of_pos_right b.positive⟩

end Solver.Machine.Transaction.Publication
