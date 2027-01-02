import Solver.Certificate.LinkedOperand
import Solver.Certificate.LinkedStackPair
import Solver.Binary.Artifact
import Solver.EndToEnd.Simulation
import Solver.CallGraph.Match

/-! Translation validation for scalar returns. The binary takes individual
fetch/decode steps. The emitted machine can stutter or run to the next
conditional branch or return. Neither side may hide a visible effect. -/
namespace Solver.Certificate.Translation
open Solver.Core Solver.EndToEnd.Simulation Solver.Certificate.LinkedValue
open Klean.Llvm
namespace SSA
open Klean.Llvm.Effect

abbrev State := Effect.State port
def control (s : State) : Control := (s.cpus 0).control
def set (s : State) (c : Control) : State := setControl (p := port) s 0 c
def resolve : Resolve := fun _ _ _ => none
def source := Effect.machine port resolve (fun _ _ _ _ _ _ => False) 0

theorem deterministic (a : State) (l : Label) (b : State) (k : Label) (c : State)
    (x : source.step a l b) (y : source.step a k c) : b = c := by
  cases x <;> cases y <;> simp_all <;> grind

def result (s : State) : Option Nat :=
  match control s with
  | .halted (.word n) => some n
  | _ => none

def summary : Solver.CallGraph.Summary (platform port) Nat where
  rely n s := ∃ z, Reachable source s z ∧ control z = .halted (.word n)
  contract n _ := observed result (fun _ => True) (fun x => ∀ v, x = some v → v = n)
    (fun _ _ => True) (fun _ => True)

theorem valid : summary.Valid (silent source) := by
  rintro n s _ ⟨z, ⟨_, run⟩, halt⟩
  have stop (a : State) (h : result a = some n) : ∀ l t, ¬source.step a l t := by
    intro l t edge
    cases edge <;> simp_all [result, control]
  refine ⟨trivial, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  intro t path v value
  obtain ⟨_, pre⟩ := silent_reachable path
  obtain ⟨_, rest⟩ := suffix deterministic (stop z (by simp [result, halt])) run pre
  change result t = some v at value
  cases rest with
  | refl => simpa [result, halt] using value.symm
  | step first _ =>
    cases first <;> simp_all [result, control]

/-- The bit is the value of the live SSA selector. Unconditional jumps
(including a jump into a phi block) are internal to a segment. -/
inductive End where
  | branch (taken : Bool)
  | ret
  deriving DecidableEq, Repr

def boundary (f : Frame) : Option End :=
  match f.block.body, f.block.term with
  | [], .cbr c _ _ => (evalVal f.rt 1 c).map (fun v => .branch (v != 0))
  | [], .ret (some _) => some .ret
  | _, _ => none

def advance (goal : End) : Nat → Control → Option Control
  | 0, _ => none
  | fuel + 1, .running f =>
    match next resolve f with
    | .tau t => match boundary f with
      | some e => if e = goal then some t else none
      | none => advance goal fuel t
    | .ret v => if boundary f = some goal then some (.halted v) else none
    | .vis .. => none
  | _, _ => none

theorem advance_sound {goal fuel x y} (ok : advance goal fuel x = some y)
    (s : State) (start : control s = x) :
    ∃ t, control t = y ∧ (silent source).step s .tau t := by
  induction fuel generalizing x s with
  | zero => contradiction
  | succ fuel ih =>
    cases x with
    | halted | faulted => contradiction
    | running f =>
      simp only [advance] at ok
      cases h : next resolve f with
      | vis => simp [h] at ok
      | ret v =>
        simp only [h] at ok
        split at ok <;> try contradiction
        cases ok
        exact ⟨_, by simp [control, setControl], rfl, 1, Steps.single (.ret s f v start h)⟩
      | tau u =>
        have edge : source.step s .tau (set s u) := .tau s f u start h
        have ctrl : control (set s u) = u := by simp [control, set, setControl]
        simp only [h] at ok
        cases b : boundary f with
        | some e =>
          simp only [b] at ok
          split at ok <;> try contradiction
          cases ok
          exact ⟨_, ctrl, rfl, 1, Steps.single edge⟩
        | none =>
          simp only [b] at ok
          obtain ⟨t, last, _, n, path⟩ := ih ok _ ctrl
          exact ⟨t, last, rfl, n+1, by rw [List.replicate_succ]; exact .step edge path⟩

end SSA


open Solver.Binary (Slice Bound)
open Solver.Machine.Image Solver.Machine.Arch.X86
open Klean.Llvm.Effect (Control)

def output (w : Nat) (s : System) : Option Nat :=
  if (widths s).isEmpty then some (maskU w ((arch s).isa.regs.get .rax).toNat) else none

def agree (w : Nat) (s : System) (u : SSA.State) := output w s = SSA.result u

/-- At a conditional transfer compare the actual flag test to the next
live SSA condition. Only direct polarity is proposed here. -/
def sync (fuel : Nat) (a : X86.Cpu) (x : Control) (op : X86.Op) : Option Control :=
  match op with
  | .jcc cc _ => SSA.advance (.branch (cc.eval a.flags)) fuel x
  | .ret => SSA.advance .ret fuel x
  | _ => some x

def cut (fuel : Nat) (s : System) (u v : SSA.State) : Prop :=
  ∃ n ns i, widths s = n :: ns ∧
    Solver.Binary.decode (fetch s.memory (arch s).isa.rip.toNat n) = some (.user i) ∧
    sync fuel (arch s).isa (SSA.control u) i.op = some (SSA.control v)

theorem sync_sound {fuel a x op y} (ok : sync fuel a x op = some y)
    (s : SSA.State) (start : SSA.control s = x) :
    ∃ t, SSA.control t = y ∧ (silent SSA.source).step s .tau t := by
  unfold sync at ok
  split at ok
  · exact SSA.advance_sound ok s start
  · exact SSA.advance_sound ok s start
  · cases ok
    exact ⟨s, start, rfl, 0, .refl _⟩

def finished (w : Nat) (sp dst : X86.Val) (a : X86.Cpu) (x : Control) : Option Nat := do
  let .halted (.word v) := x | none
  guard (a.rip == dst && a.regs.get .rsp == sp + 8 && maskU w (a.regs.get .rax).toNat == v)
  return v

/-- Search follows architectural RIP, never the order of the disassembly.
Return the schedule of widths for the instruction port and the SSA value. -/
def replay (g : List Slice) (w fuel : Nat) (sp dst : X86.Val) :
    Nat → X86.Cpu → Control → Option (List Nat × Nat)
  | 0, _, _ => none
  | n+1, a, x => do
    let .running _ := x | none
    let b ← g.find? (fun b => b.pc == a.rip.toNat)
    let .user i ← Solver.Binary.decode b.bytes | none
    let c := X86.step i a
    guard (!a.stopped && !c.stopped && c.mem.bytes == a.mem.bytes)
    let y ← sync fuel a x i.op
    let res ← (if i.op = .ret then (finished w sp dst c y).map ([], ·)
      else replay g w fuel sp dst n c y)
    return (b.bytes.length :: res.1, res.2)

def returned (sp dst : X86.Val) (z : System) : Prop :=
  (arch z).isa.rip = dst ∧ (arch z).isa.regs.get .rsp = sp + 8

def Witness (sp dst : X86.Val) (w n v : Nat) (guardAt : System → SSA.State → SSA.State → Prop)
    (s : System) (u : SSA.State) : Prop :=
  Alignment machine SSA.source (agree w) guardAt s u ∧
  (∃ z, Reachable SSA.source u z ∧ SSA.control z = .halted (.word v)) ∧
  ∃ z, Run s (List.replicate n .tau) z ∧ returned sp dst z

theorem complete {w sp dst s u v} (guardAt : System → SSA.State → SSA.State → Prop)
    (last : widths s = []) (ok : finished w sp dst (arch s).isa (SSA.control u) = some v) :
    Witness sp dst w 0 v guardAt s u := by
  unfold finished at ok
  split at ok <;> try contradiction
  next n halt =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure] at ok
    obtain ⟨_, h, eq⟩ := ok
    split at h <;> try contradiction
    next good =>
      cases eq
      simp at good
      have val := good.2
      refine ⟨.done ?_ ?_, ⟨u, .refl _, halt⟩, s, .done last, good.1⟩
      · simp [agree, output, last, SSA.result, halt, val]
      · intro l t edge
        change issue s = some (l,t) at edge
        simp [issue, last] at edge

theorem replay_sound {g w fuel sp dst n ns v s u}
    (ok : replay g w fuel sp dst n (arch s).isa (SSA.control u) = some (ns,v))
    (bound : Bound g s.memory) (lens : widths s = ns) :
    Witness sp dst w ns.length v (cut fuel) s u := by
  induction n generalizing ns s u with
  | zero => contradiction
  | succ n ih =>
    simp only [replay] at ok
    split at ok <;> try contradiction
    next f running =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨b, hit, op, dec, ok⟩ := ok
      cases op with
      | trap => contradiction
      | user i =>
        simp only [Option.bind_eq_some_iff, pure] at ok
        obtain ⟨_, legal, y, matched, ⟨tail,r⟩, rest, eq⟩ := ok
        cases eq
        have rip : b.pc = (arch s).isa.rip.toNat := by simpa using List.find?_some hit
        have fetched := bound b (List.mem_of_find?_eq_some hit)
        rw [rip] at fetched
        simp [guard] at legal
        obtain ⟨live, _, frame⟩ := legal
        obtain ⟨a, ctrl, path⟩ := sync_sound matched u rfl
        let t := put s (retire (arch s) (X86.step i (arch s).isa)) tail
        have edge : issue s = some (.tau, t) :=
          issue_of_fetch lens live fetched dec (.inl (by simp))
        have cpu : (arch t).isa = X86.step i (arch s).isa := by simp [t, arch, put, retire]
        have len : widths t = tail := by simp [t, widths, put]
        have after : Witness sp dst w tail.length r (cut fuel) t a := by
          split at rest
          · simp only [Option.map_eq_some_iff] at rest
            obtain ⟨_, fin, eq⟩ := rest
            cases eq
            exact complete (sp := sp) (dst := dst) _ len (by rw [ctrl, cpu]; exact fin)
          · exact ih (s := t) (u := a) (by rw [cpu, ctrl]; exact rest) bound len
        obtain ⟨rel, ⟨z, ⟨_, run⟩, halt⟩, endState, steps, ret⟩ := after
        obtain ⟨_, pre⟩ := path.2
        refine ⟨.move ?_ ⟨_, _, i, lens, by rw [fetched]; exact dec, ctrl.symm ▸ matched⟩
          edge (unique edge) path rel, ⟨z, ⟨_, pre.trans run⟩, halt⟩, endState, ?_, ret⟩
        · simp [agree, output, lens, SSA.result, running]
        · rw [List.length_cons, List.replicate_succ]
          refine .next edge ⟨rfl, ?_⟩ steps
          rw [cpu]
          exact congrArg X86.Mem.mk frame


/-- The result property is quantified over every reachable state. In
addition to simulation we exhibit termination and bound every finite prefix. -/
def Transferred (w n v : Nat) (guardAt : System → SSA.State → SSA.State → Prop)
    (s : System) (u : SSA.State) : Prop :=
  (cutpoints machine SSA.source (agree w) guardAt).rel s u ∧
  ContractSatisfied (silent SSA.source) u (SSA.summary.contract v u) ∧
  ContractSatisfied machine s {
    pre := fun _ => True
    post := fun t => same s t ∧ (widths t = [] → maskU w ((arch t).isa.regs.get .rax).toNat = v)
    rely := fun _ _ => True
    guarantee := same
    traceSafe := fun tr => tr.length ≤ n ∧ ∀ l ∈ tr, l = .tau } ∧
  ∃ z, Steps machine s (List.replicate n .tau) z ∧ widths z = [] ∧
    returned ((arch s).isa.regs.get .rsp) (target (arch s)) z

theorem transfer {w n v guardAt s u}
    (h : Witness ((arch s).isa.regs.get .rsp) (target (arch s)) w n v guardAt s u) :
    Transferred w n v guardAt s u := by
  obtain ⟨start, src, z, run, ret⟩ := h
  have impl := SSA.valid v u trivial src
  have sat := satisfied_observed (cutpoints machine SSA.source (agree w) guardAt) start
    (observe := output w) (view := SSA.result) (fun _ _ r => Alignment.agrees r)
    (pre := fun _ => True) (post := fun x => ∀ y, x = some y → y = v)
    (guarantee := fun _ _ => True) (safe := fun _ => True) (fun _ => trivial) impl
  refine ⟨start, impl, ⟨trivial, ?_, ?_, ?_⟩, z, run.steps, run.terminal, ret⟩
  · rintro t l b ⟨_, path⟩ edge
    obtain ⟨_, _, tail⟩ := (run.prefix_run path).2
    exact (tail.prefix_run (Steps.single edge)).1
  · rintro t ⟨ts, path⟩
    exact ⟨(run.prefix_run path).1, fun last =>
      sat.reachPost t ⟨ts, path⟩ _ (by simp [output, last])⟩
  · intro tr t path
    obtain ⟨_, rest, eq, _⟩ := run.prefix_run path
    have len := congrArg List.length eq
    simp at len
    refine ⟨by omega, fun l mem => ?_⟩
    have m : l ∈ List.replicate n Label.tau := eq.symm ▸ List.mem_append_left rest mem
    exact (List.mem_replicate.mp m).2

open Solver.Binary.Artifact

/-- Check the symbol name, address, size and executable file slice in
the very same parsed file. No disassembler or proposed address is trusted. -/
def Installed (file : File) (f : Fn) (pc : Nat) (xs : Chunks) : Prop :=
  (∃ tab slot, file.symbol tab slot pc xs.flatten.length true
    (some f.name.toUTF8.data.toList) = true) ∧
  ∃ img, parse file.bytes false = some img ∧ ∀ before,
    fetch (load img before) pc xs.flatten.length = xs.flatten

theorem install {file : File} {f pc xs img r tab slot}
    (parsed : parse file.bytes false = some img) (valid : Mapping.ok r file)
    (mem : r.segment file ∈ img.segments)
    (symbol : file.symbol tab slot pc (List.flatten xs).length true
      (some (Fn.name f).toUTF8.data.toList) = true)
    (extent : r.base ≤ pc ∧ pc + xs.flatten.length ≤ r.base + r.len)
    (raw : file.slice (r.off + (pc-r.base)) xs.flatten.length = xs.flatten) :
    Installed file f pc xs := by
  refine ⟨⟨_, _, symbol⟩, img, parsed, fun before => ?_⟩
  rw [fetch_slice valid mem (load_loaded (parse_check parsed) before) extent.1 extent.2, raw]

def arguments (f : Fn) (a : X86.Cpu) : List Word :=
  f.params.zipIdx.map fun ((_, ty), i) => maskU ty.bits (argument a i)

def initial (mem : PhysicalMemory) (a : X86.Cpu) (ns : List Nat) : System :=
  ⟨fun _ => ⟨⟨a, .user, fun _ => 0, fun _ => 0, 0, false, []⟩, ns, fun _ => none, ()⟩,
    mem, (), fun _ => (), (), (), ()⟩

def checkInput (f : Fn) (pc : Nat) (xs : Chunks) (fuel : Nat) (a : X86.Cpu) :
    Option (List Nat × Nat) := do
  let .i w := f.ret | none
  guard (f.params.all fun (_, ty) => match ty with
    | .i bits => 0 < bits && bits ≤ 64
    | .ptr => true
    | _ => false)
  guard (0 < w && w ≤ 64 && a.rip.toNat == pc)
  let x ← Effect.enter f (arguments f a) { mem := Mem.empty }
  let sp := a.regs.get .rsp
  replay (Solver.Binary.layout pc xs) w fuel sp (a.readMem .q sp) fuel a x

def ClosedForProperty (file : File) (f : Fn) (pc : Nat) (xs : Chunks) (fuel : Nat)
    (a : X86.Cpu) (ns : List Nat) (v : Nat) : Prop :=
  Installed file f pc xs ∧ a.rip.toNat = pc ∧
  ∃ img, parse file.bytes false = some img ∧
  LinkedStack.AtEntry f (arguments f a) { mem := Mem.empty } fun x =>
    ∀ before u, Transferred f.ret.bits ns.length v (cut fuel)
      (initial (load img before) a ns) (SSA.set u x)

theorem closed {file f pc xs fuel a ns v} (link : Installed file f pc xs)
    (ok : checkInput f pc xs fuel a = some (ns,v)) :
    ClosedForProperty file f pc xs fuel a ns v := by
  unfold checkInput at ok
  split at ok <;> try contradiction
  next w ty =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, _, valid, x, start, run⟩ := ok
    simp [guard] at valid
    obtain ⟨img, parsed, raw⟩ := link.2
    refine ⟨link, valid.2.2, img, parsed, x, start, fun before u => transfer ?_⟩
    rw [ty]
    apply replay_sound (g := Solver.Binary.layout pc xs) (sp := a.regs.get .rsp)
      (dst := a.readMem .q (a.regs.get .rsp)) (n := fuel) _ (Solver.Binary.Control.bound_chunks (raw before)) rfl
    simpa [SSA.control, SSA.set, Effect.setControl, initial, arch, widths, Ty.bits] using run


/-- Straight-line constant returns need no concrete data-state sample.
Keep the SSA entry until the final instruction, then match its RET. -/
theorem align_return {w s z u t n}
    (run : Run s (List.replicate (n+1) .tau) z)
    (before : SSA.result u = none) (after : agree w z t)
    (path : (silent SSA.source).step u .tau t) :
    Alignment machine SSA.source (agree w) (fun _ _ _ => True) s u := by
  induction n generalizing s with
  | zero =>
    cases run with
    | next edge _ tail =>
      cases tail with
      | done last =>
        refine .move ?_ trivial edge (unique edge) path (.done after ?_)
        · cases h : widths s <;> simp [issue, h, agree, output, before] at edge ⊢
        · intro l b step
          change issue z = some (l,b) at step
          simp [issue, last] at step
  | succ n ih =>
    rw [List.replicate_succ] at run
    cases run with
    | next edge _ tail =>
      refine .move ?_ trivial edge (unique edge) ⟨rfl, 0, .refl _⟩ (ih tail)
      cases h : widths s <;> simp [issue, h, agree, output, before] at edge ⊢

def Constant (file : File) (f : Fn) (pc : Nat) (xs : Chunks) (v : Nat) : Prop :=
  Installed file f pc xs ∧
  ∃ img, parse file.bytes false = some img ∧
  ∀ (a : X86.Cpu), a.stopped = false → a.rip.toNat = pc →
    X86.canonical (a.readMem .q (a.regs.get .rsp)) = true →
    ∀ rt, LinkedStack.AtEntry f (arguments f a) rt fun x => ∀ before u,
      Transferred f.ret.bits xs.length (maskU f.ret.bits v) (fun _ _ _ => True)
        (initial (load img before) a (xs.map List.length)) (SSA.set u x)

theorem constant {file f pc xs v} (link : Installed file f pc xs)
    (ok : returns f v = true ∧ check pc none xs = some (.ret v)) : Constant file f pc xs v := by
  obtain ⟨ret, code⟩ := ok
  obtain ⟨img, parsed, raw⟩ := link.2
  refine ⟨link, img, parsed, fun a live rip canon rt => ?_⟩
  have start : ∃ x, Effect.enter f (arguments f a) rt = some x ∧
      (∀ u, SSA.result (SSA.set u x) = none) ∧
      SSA.advance .ret 1 x = some (.halted (.word (maskU f.ret.bits v))) := by
    unfold returns at ret
    split at ret <;> try contradiction
    next _ val w blocks ty =>
      have eq := eq_of_beq (Bool.and_eq_true_iff.mp ret).2
      simp [Effect.enter, blocks, SSA.result, SSA.control, SSA.set, Effect.setControl,
        SSA.advance, SSA.boundary, Effect.next, Effect.localTerm, finish, evalScalar, ty, Ty.bits, eq]
  obtain ⟨x, entered, empty, go⟩ := start
  refine ⟨x, entered, fun before u => transfer ?_⟩
  let s := initial (load img before) a (xs.map List.length)
  obtain ⟨z, run, post⟩ := execute (s := s) code (covers_fetch (raw before)) rfl live canon rip
    (by simp [known])
  obtain ⟨t, halt, path⟩ := SSA.advance_sound go (SSA.set u x)
    (by simp [SSA.control, SSA.set, Effect.setControl])
  have len : xs.length ≠ 0 := by
    intro h
    simp [List.length_eq_zero_iff.mp h, LinkedValue.check] at code
  have tr : trace xs (.ret v) = List.replicate xs.length .tau := by
    unfold trace
    conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ xs.length by omega)]
    rw [List.replicate_succ']
    rfl
  rw [tr] at run
  refine ⟨?_, ⟨t, ⟨_, path.2.choose_spec⟩, halt⟩, z, run, post.1, post.2.1⟩
  have final : agree f.ret.bits z t := by
    simp [agree, output, run.terminal, SSA.result, halt, post.2.2]
  rw [← Nat.sub_add_cancel (show 1 ≤ xs.length by omega)] at run
  exact align_return run (empty u) final path

end Solver.Certificate.Translation
