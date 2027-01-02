import Solver.Certificate.CounterSchedule
import Solver.Core.Separation
import Solver.CallGraph.FieldContract

/-! The local ISA word and the physical bytes are different observations.
Protect the fetch windows as well as the shared slot. Only the proof
projection freezes memory, never an execution step. -/
namespace Solver.Certificate.CounterSchedule
open Solver.Core Solver.Core.ByteEffects Solver.Binary Solver.Machine.Image
open Solver.Machine.Arch.X86 Solver.Certificate.CounterTransfer Klean.Flow

variable {p : Platform} {i : CpuId} {frame : Region} {s u t : World p}
  {bs : List Slice} {n : Nat}

def textBytes (code : List Slice) : Region := fun a =>
  ∃ b ∈ code, ∃ k ∈ List.range' b.pc b.bytes.length, UInt64.ofNat k = a

def protectedBytes (q : Plan) (addr : PhysAddr) (extra : Region) :=
  union (textBytes q.code) (union (span addr 8) extra)

structure PeerStep (i : CpuId) (frame : Region) (s u : World p) : Prop where
  cpu_eq : cpu u i = cpu s i
  effect : ∃ writes, Separation.Disjoint writes frame ∧ WritesWithin writes s.memory u.memory

theorem peer_write {base : PhysAddr} {width : Nat}
    (apart : Separation.Disjoint (span base width) frame) (data : Nat → UInt8) :
    PeerStep i frame s { s with memory := write s.memory base width data } :=
  ⟨rfl, _, apart, write_visible_frame (fun _ h => h)⟩

open Solver.CallGraph Solver.CallGraph.Field in
theorem PeerStep.dispatch {T S : Type} {f : FieldId} {k : FieldContract f T S}
    {w d : Field.World T} {observe : PhysicalMemory → Option T} {target : T}
    (step : PeerStep i frame s u) (inv : WorldInv k w)
    (locality : Separation.Local frame observe) (loaded : observe s.memory = some target)
    (origin : Produced k w target) (ext : WorldExtension k w d) :
    WorldInv k (w.link d) ∧ observe u.memory = some target ∧ Satisfies k (w.link d) target := by
  obtain ⟨_, apart, effect⟩ := step.effect
  exact inv.peer locality apart effect loaded origin ext

theorem peer_changes_memory :
    ∃ (p : Platform) (s u : World p), PeerStep 0 (span 0 8) s u ∧ u.memory ≠ s.memory := by
  let p : Platform := ⟨.x86_64, .sc, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩
  let x : Arch := ⟨{}, .kernel, fun _ => 0, fun _ => 0, 0, false, []⟩
  let start : World p := ⟨fun _ => ⟨x, (), fun _ => none, ()⟩, fun _ => 0, (), fun _ => (), (), (), ()⟩
  have sep : Separation.Disjoint (span 8 1) (span 0 8) :=
    Separation.disjoint_symm (Separation.disjoint_spans (by decide) (by decide))
  refine ⟨p, start, _, peer_write sep (fun _ => 1), fun eq => ?_⟩
  have bad : (1 : UInt8) = 0 := congrFun eq 8
  contradiction

/-- Count all transitions. The list only counts local retirements. -/
inductive InterleavedRuns (i : CpuId) (frame : Region) :
    Nat → List Slice → World p → World p → Prop
  | done (s : World p) : InterleavedRuns i frame 0 [] s s
  | outside {n bs s u t : _} : PeerStep i frame s u → InterleavedRuns i frame n bs u t →
      InterleavedRuns i frame (n+1) bs s t
  | own {n : Nat} {b : Slice} {bs s y t : _} : (cpu s i).isa.rip.toNat = b.pc →
      tick (fetch s.memory b.pc b.bytes.length) (cpu s i) = some y →
      InterleavedRuns i frame n bs (replaceCpu s i { s.cpus i with arch := y }) t →
      InterleavedRuns i frame (n+1) (b :: bs) s t

theorem Runs.embed (h : Runs i bs s t) (frame : Region) :
    ∃ n, InterleavedRuns i frame n bs s t := by
  induction h with
  | done => exact ⟨_, .done _⟩
  | own pc step _ ih => exact ⟨_, .own pc step ih.choose_spec⟩
  | outside mem eq _ ih =>
    exact ⟨_, .outside ⟨eq, fun _ => False, fun _ h => h.elim,
      fun a _ => congrFun mem a⟩ ih.choose_spec⟩

theorem InterleavedRuns.agree (h : InterleavedRuns i frame n bs s t) :
    Separation.Agree frame t.memory s.memory := by
  induction h with
  | done => exact fun _ _ => rfl
  | own _ _ _ ih => exact ih
  | outside step _ ih =>
    obtain ⟨_, apart, effect⟩ := step.effect
    exact fun a ha => (ih a ha).trans (Separation.frame_preserve apart effect a ha)

private def freeze (m : PhysicalMemory) (s : World p) : World p := { s with memory := m }

private theorem project {m : PhysicalMemory} (h : InterleavedRuns i frame n bs s t)
    (text : Within (textBytes bs) frame) (init : Separation.Agree frame s.memory m) :
    Runs i bs (freeze m s) (freeze m t) := by
  induction h with
  | done => exact .done _
  | @outside _ _ _ v _ step _ ih =>
    obtain ⟨_, apart, effect⟩ := step.effect
    exact .outside (u := freeze m v) rfl step.cpu_eq (ih text fun a ha =>
      (Separation.frame_preserve apart effect a ha).trans (init a ha))
  | @own n b bs s y t pc step _ ih =>
    have eq : fetch s.memory b.pc b.bytes.length = fetch m b.pc b.bytes.length := by
      rw [fetch_range, fetch_range]
      exact List.map_congr_left fun k hk => init _ (text _ ⟨b, .head _, k, hk, rfl⟩)
    rw [eq] at step
    exact .own pc step (ih (by
      rintro a ⟨z, hz, rest⟩
      exact text a ⟨z, .tail _ hz, rest⟩) init)

private theorem restore {m : PhysicalMemory} {cfg : Cfg} {r : Route} {key : String}
    {h : World p} {x : Arch} {addr : X86.Val}
    (proof : Routed r cfg key i (freeze m s) (freeze m h) (freeze m u) (freeze m t)
      (fun y => cut x (cpu y i)) (count i addr)) :
    Routed r cfg key i s h u t (fun y => cut x (cpu y i)) (count i addr) := by
  let M := cuts (freeze m s) (freeze m u) (freeze m t)
  have lift : ∀ a l b, (cuts s u t).step a l b → M.step (freeze m a) l (freeze m b) := by
    rintro _ _ _ ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  have reach : ∀ a, Reachable (cuts s u t) s a → Reachable M (freeze m s) (freeze m a) :=
    Reachable.invariant_induction (.refl _) fun _ _ _ ha edge => ha.step (lift _ _ _ edge)
  have c := proof.concrete
  exact ⟨proof.walk, proof.safe, proof.exit,
    ⟨⟨c.balanced.initPre,
      fun a l b ha edge => c.balanced.stepGuar (freeze m a) l (freeze m b) (reach a ha) (lift a l b edge),
      fun a ha => c.balanced.reachPost (freeze m a) (reach a ha), fun _ _ _ => trivial⟩,
     fun R a ha => c.ownership R (freeze m a) (reach a ha), c.interior, c.valid, c.acquire,
     c.release, c.inc, c.dec, c.reduction, c.flags, c.restored⟩⟩

/-- Lift any existing checked receipt to arbitrary schedules. Both the
branch observation and the complete transfer refer to the actual states. -/
theorem peer_interleaved {img pc slot c q cfg r key}
    (receipt : Interleaved img pc slot c q cfg r key)
    {x : Arch} {h : World p} {l k : Nat}
    (start : cpu s i = x) (loaded : Loaded img s.memory) (input : domain c q pc slot x = true)
    (text : Within (textBytes q.code) frame)
    (first : InterleavedRuns i frame n q.first s h)
    (second : InterleavedRuns i frame l q.second h u)
    (last : InterleavedRuns i frame k q.last u t) :
    (∃ d, Local (q.body ++ [q.dec]) (cpu h i) d ∧ d.isa.flags.zf = false ∧
        Local [q.test] d (cpu u i)) ∧
    Routed r cfg key i s h u t (fun y => cut x (cpu y i)) (count i (x.isa.gsBase + slot)) ∧
    Separation.Agree frame t.memory s.memory := by
  have sub : ∀ bs, (∀ z ∈ bs, z ∈ q.code) → Within (textBytes bs) frame := by
    rintro _ inc a ⟨z, hz, rest⟩
    exact text a ⟨z, inc z hz, rest⟩
  have before : Separation.Agree frame u.memory s.memory :=
    fun a ha => (second.agree a ha).trans (first.agree a ha)
  obtain ⟨flag, transfer⟩ := receipt.2 (freeze s.memory s) i x start loaded input _ _ _
    (project first (sub _ fun z hz => by simp [Plan.code, hz]) (fun _ _ => rfl))
    (project second (sub _ fun z hz => by simp [Plan.code, hz]) first.agree)
    (project last (sub _ fun z hz => by simp [Plan.code, hz]) before)
  exact ⟨flag, restore transfer, fun a ha => (last.agree a ha).trans (before a ha)⟩

/-- Recover the original universal conclusion by embedding all three legs.
The existing two-CPU existence witness is unchanged. -/
theorem legacy_interleaved {img pc slot c q cfg r key}
    (receipt : Interleaved img pc slot c q cfg r key)
    {x : Arch} {h : World p}
    (start : cpu s i = x) (loaded : Loaded img s.memory) (input : domain c q pc slot x = true)
    (first : Runs i q.first s h) (second : Runs i q.second h u) (last : Runs i q.last u t) :
    (∃ d, Local (q.body ++ [q.dec]) (cpu h i) d ∧ d.isa.flags.zf = false ∧
        Local [q.test] d (cpu u i)) ∧
    Routed r cfg key i s h u t (fun y => cut x (cpu y i)) (count i (x.isa.gsBase + slot)) := by
  obtain ⟨_, sh⟩ := first.embed (textBytes q.code)
  obtain ⟨_, hu⟩ := second.embed (textBytes q.code)
  obtain ⟨_, ut⟩ := last.embed (textBytes q.code)
  have result := peer_interleaved receipt start loaded input (fun _ hz => hz) sh hu ut
  exact ⟨result.1, result.2.1⟩

end Solver.Certificate.CounterSchedule
