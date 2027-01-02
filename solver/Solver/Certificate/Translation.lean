import Lean
import Solver.Certificate.LinkedOperand
import Solver.Certificate.LinkedStackPair
import Solver.Binary.Artifact
import Solver.Core.Simulation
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

def summaryFor (src : MachineSemantics (platform port)) : Solver.CallGraph.Summary (platform port) Nat where
  rely n s := ∃ z, Reachable src s z ∧ control z = .halted (.word n)
  contract n _ := observed result (fun _ => True) (fun x => ∀ v, x = some v → v = n)
    (fun _ _ => True) (fun _ => True)

abbrev summary := summaryFor source

theorem validFor {r : Resolve} {h : Handler port}
    (det : ∀ a l b k c, (Effect.machine port r h 0).step a l b →
      (Effect.machine port r h 0).step a k c → b = c) :
    (summaryFor (Effect.machine port r h 0)).Valid (silent (Effect.machine port r h 0)) := by
  rintro n s _ ⟨z, ⟨_, run⟩, halt⟩
  have stop (a : State) (res : result a = some n) : ∀ l t, ¬(Effect.machine port r h 0).step a l t := by
    intro l t edge
    cases edge <;> simp_all [result, control]
  refine ⟨trivial, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  intro t path v value
  obtain ⟨_, pre⟩ := silent_reachable path
  obtain ⟨_, rest⟩ := suffix det (stop z (by simp [result, halt])) run pre
  change result t = some v at value
  cases rest with
  | refl => simpa [result, halt] using value.symm
  | step first _ =>
    cases first <;> simp_all [result, control]

theorem valid : summary.Valid (silent source) := validFor deterministic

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

/-- Transfer any observable SSA contract that tolerates internal stutters. -/
theorem transfer_observed {src : MachineSemantics (Effect.platform port)} {w guardAt s u pre post guarantee safe}
    (start : (cutpoints machine src (agree w) guardAt).rel s u)
    (stutter : ∀ x, guarantee x x)
    (impl : ContractSatisfied (silent src) u
      (observed SSA.result pre post guarantee safe)) :
    ContractSatisfied machine s
      (observed (output w) pre post guarantee fun tr => safe (mapTrace some tr)) :=
  satisfied_observed (cutpoints machine src (agree w) guardAt) start
    (observe := output w) (view := SSA.result) (fun _ _ r => Alignment.agrees r) stutter impl

theorem transfer_return_contract {w guardAt s u pre post guarantee safe}
    (start : (cutpoints machine SSA.source (agree w) guardAt).rel s u)
    (stutter : ∀ x, guarantee x x)
    (impl : ContractSatisfied (silent SSA.source) u
      (observed SSA.result pre post guarantee safe)) :
    ContractSatisfied machine s
      (observed (output w) pre post guarantee fun tr => safe (mapTrace some tr)) :=
  transfer_observed (src := SSA.source) (w := w) (guardAt := guardAt) start stutter impl

theorem transfer {w n v guardAt s u}
    (h : Witness ((arch s).isa.regs.get .rsp) (target (arch s)) w n v guardAt s u) :
    Transferred w n v guardAt s u := by
  obtain ⟨start, src, z, run, ret⟩ := h
  have impl := SSA.valid v u trivial src
  have sat := transfer_return_contract (w := w) (guardAt := guardAt) start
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
theorem align_return {src : MachineSemantics (Effect.platform port)} {w s z u t n}
    (run : Run s (List.replicate (n+1) .tau) z)
    (before : SSA.result u = none) (after : agree w z t)
    (path : (silent src).step u .tau t) :
    Alignment machine src (agree w) (fun _ _ _ => True) s u := by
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

namespace Symbolic

/-- Split open guards before taking either continuation. This keeps the
successor PC and block label concrete even for an unknown register file. -/
def fork (b : Bool) (yes no : Prop) : Prop :=
  (b = true → yes) ∧ (b = false → no)

def jump (f : Effect.Frame) (label : String) : Control :=
  match f.fn.blocks.find? (fun b => b.label == label) with
  | some b => .running ⟨f.fn, b, f.rt.arrive f.block.label⟩
  | none => .faulted "missing target"

/-- Put constants on the left of unsigned addition. Delta reduction
of Nat.add otherwise recurses on a potentially full-width immediate. -/
def localStep (f : Effect.Frame) : Effect.Outcome :=
  match f.block.body with
  | ⟨dst, .binop .add ⟨false, false, _, _⟩ w lhs (.int _ c)⟩ :: rest =>
    let m := if w == 0 then 32 else w
    match evalScalar f.rt m lhs with
    | some (.word x) =>
      let y := mask m c
      let value := maskU m ((BitVec.ofNat m y).toNat + (BitVec.ofNat m x).toNat)
      .tau (Effect.resume f rest (f.rt.bindResult dst (.word value)))
    | _ => Effect.next SSA.resolve f
  | _ => Effect.next SSA.resolve f

private theorem localStep_eq (f : Effect.Frame) : localStep f = Effect.next SSA.resolve f := by
  unfold localStep
  split
  · next dst _ _ w lhs bits c rest body =>
    dsimp only
    split
    · next x val =>
      simp only [Effect.next, body, Effect.internal, applyInstr, val]
      simp [evalScalar, evalBinary, deferred, evalBinop, Nat.add_comm]
    · rfl
  · rfl

/-- Split deferred overflow before it can block reduction of a later
selector. A poison arm still has to reach a defined return. -/
def guarded (f : Effect.Frame) : Option (Bool × Control × Control) :=
  match f.block.body with
  | ⟨dst, .binop op ⟨false, true, false, false⟩ w lhs rhs⟩ :: rest =>
    let m := if w == 0 then 32 else w
    match evalScalar f.rt m lhs, evalScalar f.rt m rhs with
    | some (.word x), some (.word y) =>
      let a := (BitVec.ofNat m x).toNat
      let b := (BitVec.ofNat m y).toNat
      let go := fun v => Effect.resume f rest (f.rt.bindResult dst v)
      let check := fun n => some (decide (n < 2^m), go (.word (maskU m n)), go .poison)
      match op with
      | .mul => check (a * b)
      | .shl => if b < m then check (a * 2^b) else none
      | _ => none
    | _, _ => none
  | ⟨dst, .select cond ty t e⟩ :: rest =>
    match evalScalar f.rt 1 cond, evalScalar f.rt ty.bits t, evalScalar f.rt ty.bits e with
    | some (.word c), some a, some b =>
      match a, b with
      | .word _, .word _ => none
      | _, _ => some (c != 0, Effect.resume f rest (f.rt.bindResult dst a),
                     Effect.resume f rest (f.rt.bindResult dst b))
    | _, _, _ => none
  | _ => none

theorem guarded_sound {f : Effect.Frame} {c t e} (ok : guarded f = some (c,t,e)) :
    Effect.next SSA.resolve f = .tau (if c then t else e) := by
  unfold guarded at ok
  split at ok <;> try contradiction
  · next dst op w lhs rhs rest body =>
    dsimp only at ok
    split at ok <;> try contradiction
    next x y hx hy =>
      generalize hm : (if w == 0 then 32 else w) = m at ok hx hy
      split at ok <;> try contradiction
      · cases ok
        simp only [Effect.next, body, Effect.internal, applyInstr, hm, hx, hy]
        simp [evalBinary, deferred, evalBinop]
        split <;> rename_i h <;> simp [← Nat.not_le, h]
      · split at ok <;> try contradiction
        rename_i small
        simp only [BitVec.toNat_ofNat] at small
        cases ok
        simp only [Effect.next, body, Effect.internal, applyInstr, hm, hx, hy]
        simp [evalBinary, deferred, evalBinop, Nat.not_le.mpr small]
        split <;> rename_i h <;> simp [← Nat.not_le, h]
  · next dst cond ty lhs rhs rest body =>
    split at ok <;> try contradiction
    next v a b hv ha hb =>
      cases a <;> cases b <;> try contradiction
      all_goals
        cases ok
        simp only [Effect.next, body, Effect.internal, applyInstr, hv, ha, hb]
        by_cases h : v = 0 <;> simp [h]

def source (k : Nat → Prop) : Nat → Control → Prop
  | fuel+1, .running f =>
    match f.block.body, f.block.term with
    | [], .cbr c t e =>
      match evalVal f.rt 1 c with
      | some v => fork (v != 0) (source k fuel (jump f t)) (source k fuel (jump f e))
      | none => False
    | _, _ =>
      match guarded f with
      | some (c, t, e) => fork c (source k fuel t) (source k fuel e)
      | none =>
        match localStep f with
        | .tau y => source k fuel y
        | .ret (.word v) => k v
        | _ => False
  | _, _ => False

private theorem source_sound {k fuel x} (ok : source k fuel x)
    (u : SSA.State) (ctrl : SSA.control u = x) :
    ∃ v t, k v ∧ SSA.control t = .halted (.word v) ∧ (silent SSA.source).step u .tau t := by
  induction fuel generalizing x u with
  | zero => contradiction
  | succ fuel ih =>
    cases x with
    | halted | faulted => contradiction
    | running f =>
      have follow (y) (edge : Effect.next SSA.resolve f = .tau y) (rest : source k fuel y) :
          ∃ v t, k v ∧ SSA.control t = .halted (.word v) ∧ (silent SSA.source).step u .tau t := by
        obtain ⟨v, t, good, halt, _, n, path⟩ := ih rest (SSA.set u y)
          (by simp [SSA.control, SSA.set, Effect.setControl])
        exact ⟨v, t, good, halt, rfl, n+1, by
          rw [List.replicate_succ]
          exact .step (.tau u f y ctrl edge) path⟩
      simp only [source] at ok
      split at ok
      · next c t e body term =>
        split at ok
        · next v val =>
          have go (label) (eq : (if v != 0 then t else e) = label) (rest : source k fuel (jump f label)) :
              Effect.next SSA.resolve f = .tau (jump f label) := by
            simp at eq
            simp [Effect.next, body, term, Effect.localTerm, finish, val, eq, jump]
            unfold jump at rest
            split at rest <;> rename_i hit <;> rw [hit] <;> first | rfl | (cases fuel <;> contradiction)
          cases h : v != 0
          · exact follow _ (go e (by simp [h]) (ok.2 h)) (ok.2 h)
          · exact follow _ (go t (by simp [h]) (ok.1 h)) (ok.1 h)
        · contradiction
      · split at ok
        · next c t e hit =>
          have step := guarded_sound hit
          cases h : c
          · exact follow _ (by simpa [h] using step) (ok.2 h)
          · exact follow _ (by simpa [h] using step) (ok.1 h)
        · rw [localStep_eq] at ok
          split at ok
          · next y edge => exact follow y edge ok
          · next v edge =>
            exact ⟨v, _, ok, by simp [SSA.control, Effect.setControl], rfl, 1,
              Steps.single (.ret u f (.word v) ctrl edge)⟩
          · contradiction

/-- The low half of a signed product is independent of signedness. -/
theorem lowProduct (x y : X86.Val) : (X86.Value.imulPair .q x y).1 = x * y := by
  have signed (v : X86.Val) : X86.Value.sval .q v = v.toInt := by
    simp only [X86.Value.sval, X86.Value.uval, X86.Value.trunc_q, BitVec.toInt_eq_msb_cond]
    rfl
  have low (p : Int) :
      BitVec.ofNat 64 ((p % 2^128).toNat % 2^64) = BitVec.ofInt 64 p := by
    rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_ofInt]
    have h := Int.toNat_emod (Int.emod_nonneg p (by decide : (2:Int)^128 ≠ 0))
      (by decide : (0:Int) ≤ 2^64)
    rw [Int.emod_emod_of_dvd _ (by decide : (2:Int)^64 ∣ 2^128)] at h
    exact h.symm
  simp only [X86.Value.imulPair, signed]
  exact (low _).trans (by rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt])

def machineStep (i : X86.Instr) (a : X86.Cpu) : X86.Cpu :=
  match i.op with
  | .bin .add z (.reg r h) (.imm k) =>
    let x := a.getReg z r h
    let y := X86.Value.trunc z k
    let t := a.setFlags (X86.Flags.add z x y a.flags)
    (t.setReg z r (X86.Value.trunc z (y + x)) h).setRip (a.rip + BitVec.ofNat 64 i.len)
  | .imulr .q dst (.reg r false) (some k) =>
    { X86.step i a with regs := a.regs.set dst (a.regs.get r * k) }
  | .lea z r ea =>
    if ea.lock then X86.step i a else
    let nr := a.rip + BitVec.ofNat 64 i.len
    let base := ea.base.map (a.regs.get ·) |>.getD 0
    let index := ea.index.map (a.regs.get · * ea.scale.toVal) |>.getD 0
    let addr := if ea.ripRel then nr + ea.disp else ea.disp + (base + index)
    (a.setReg z r addr).setRip nr
  | _ => X86.step i a

private theorem machineStep_eq (i : X86.Instr) (a : X86.Cpu) (live : a.stopped = false) :
    machineStep i a = X86.step i a := by
  unfold machineStep
  split
  · next z r h k op =>
    rcases i with ⟨o, n⟩
    change o = _ at op
    subst o
    simp [X86.step, live, X86.wellFormed2, X86.Operand.isMem, X86.Cpu.readOperand, X86.Cpu.writeOperand,
      X86.Flags.addResult, BitVec.add_comm]
  · next dst r k op =>
    rcases i with ⟨o, n⟩
    change o = _ at op
    subst o
    simp [X86.step, live, show X86.imulrEncodable .q = true from rfl, X86.Cpu.readOperand, X86.Cpu.getReg,
      X86.Cpu.undefBit, X86.Cpu.setFlags, X86.Cpu.setReg, X86.Cpu.setRip, lowProduct]
  · next z r ea op =>
    rcases i with ⟨o, n⟩
    change o = _ at op
    subst o
    split
    · rfl
    next unlocked =>
      cases eb : ea.base <;> cases ei : ea.index <;>
        simp [X86.step, live, unlocked, X86.Ea.offset, eb, ei, BitVec.add_comm]
  · rfl

/-- Evaluate the shared instruction semantics over an open CPU. Only RET
consumes the return address. All other edges must preserve the data memory. -/
def binary (g : Solver.Binary.Graph) (w v : Nat) (sp : X86.Val) : Nat → X86.Cpu → Prop
  | 0, _ => False
  | fuel+1, a =>
    match g.find? (fun b => b.1 == a.rip.toNat) with
    | none => False
    | some b =>
      match b.2 with
      | .user i =>
        match i.op with
        | .ret => a.regs.get .rsp = sp ∧ maskU w (a.regs.get .rax).toNat = v
        | .jcc cc d =>
          let nr := a.rip + BitVec.ofNat 64 i.len
          fork (cc.eval a.flags)
            (X86.canonical (nr + d) = true ∧ binary g w v sp fuel (a.setRip (nr + d)))
            (binary g w v sp fuel (a.setRip nr))
        | .jmp (.rel d) =>
          let dst := a.rip + BitVec.ofNat 64 i.len + d
          X86.canonical dst = true ∧ binary g w v sp fuel (a.setRip dst)
        | _ =>
          let c := machineStep i a
          let pc := BitVec.ofNat 64 b.1 + BitVec.ofNat 64 i.len
          c.stopped = false ∧ c.mem = a.mem ∧ c.rip = pc ∧
            binary g w v sp fuel { c with rip := pc, ms := none, mem := a.mem }
      | _ => False

private def Executes (w v fuel : Nat) (sp : X86.Val) (a : X86.Cpu) (mem : PhysicalMemory) : Prop :=
  ∃ ns : List Nat, 0 < ns.length ∧ ns.length ≤ fuel ∧
    ∀ s : System, s.memory = mem → (arch s).isa = a → widths s = ns →
      ∃ z, Run s (List.replicate ns.length .tau) z ∧
        returned sp (a.readMem .q sp) z ∧ output w z = some v

private theorem binary_sound {g code w v fuel sp mem} {a : X86.Cpu}
    (lift : Solver.Binary.lift code = some g) (bound : Bound code mem)
    (live : a.stopped = false) (canon : X86.canonical (a.readMem .q sp) = true)
    (ok : binary g w v sp fuel a) :
    Executes w v fuel sp a mem := by
  induction fuel generalizing a with
  | zero => contradiction
  | succ fuel ih =>
    simp only [binary] at ok
    split at ok
    · contradiction
    next b hit =>
      split at ok
      next i op =>
        have rip : b.1 = a.rip.toNat := by simpa using List.find?_some hit
        have member : (b.1, b.2) ∈ g := List.mem_of_find?_eq_some hit
        rw [op, rip] at member
        obtain ⟨block, memBlock, rip, dec⟩ := (Solver.Binary.lift_exact lift _ _).mp member
        have fetched := bound block memBlock
        rw [rip] at fetched
        have edge (s : System) (ns : List Nat) (mem' : s.memory = mem)
            (cpu : (arch s).isa = a) (lens : widths s = block.bytes.length :: ns) :
            issue s = some (.tau, put s (retire (arch s) (X86.step i a)) ns) := by
          subst a
          exact issue_of_fetch lens live (mem' ▸ fetched) dec (.inl (by simp))
        have follow (c : X86.Cpu) (eq : X86.step i a = c) (running : c.stopped = false)
            (frame : c.mem = a.mem) (rest : binary g w v sp fuel c) :
            Executes w v (fuel+1) sp a mem := by
          obtain ⟨ns, _, len, tail⟩ := ih running (by simpa only [X86.Cpu.readMem, frame] using canon) rest
          refine ⟨block.bytes.length :: ns, Nat.succ_pos _, Nat.succ_le_succ len, ?_⟩
          intro s memory cpu lens
          have step := edge s ns memory cpu lens
          rw [eq] at step
          obtain ⟨z, run, ret, val⟩ := tail (put s (retire (arch s) c) ns) memory
            (show (arch (put s (retire (arch s) c) ns)).isa = c by simp [arch, put, retire])
            (by simp [widths, put])
          rw [List.length_cons, List.replicate_succ]
          simp only [X86.Cpu.readMem, frame] at ret
          exact ⟨z, .next step ⟨rfl, by simp [arch, put, retire, frame, ← cpu]⟩ run, ret, val⟩
        split at ok
        · next op =>
          obtain ⟨stack, val⟩ := ok
          have ret : X86.step i a = { a.setReg .q .rsp (sp + 8) with rip := a.readMem .q sp } := by
            rcases i with ⟨o, n⟩
            change o = _ at op
            subst o
            simp [X86.step, live, stack, canon]
          refine ⟨[block.bytes.length], Nat.succ_pos _, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
          intro s memory cpu lens
          have step := edge s [] memory cpu lens
          rw [ret] at step
          refine ⟨_, .next step ⟨rfl, ?_⟩ (.done ?_), ?_, ?_⟩
          · simp [arch, put, retire, X86.Cpu.setReg, ← cpu]
          · simp [widths, put]
          · simp [returned, arch, put, retire, X86.Cpu.setReg, X86.Value.writeView]
          · simp [output, arch, put, retire, widths, X86.Cpu.setReg, val]
        · next cc d op =>
          rcases i with ⟨o, n⟩
          change o = _ at op
          subst o
          cases h : cc.eval a.flags
          · exact follow (a.setRip (a.rip + BitVec.ofNat 64 n)) (by simp [X86.step, live, h]) live rfl (ok.2 h)
          · obtain ⟨can, go⟩ := ok.1 h
            exact follow (a.setRip (a.rip + BitVec.ofNat 64 n + d)) (by simp [X86.step, live, h, X86.Cpu.setRipChecked, can]; rfl) live rfl go
        · next d op =>
          rcases i with ⟨o, n⟩
          change o = _ at op
          subst o
          obtain ⟨can, go⟩ := ok
          exact follow (a.setRip (a.rip + BitVec.ofNat 64 n + d))
            (by simp [X86.step, live, X86.Cpu.setRipChecked, can]; rfl) live rfl go
        · obtain ⟨active, frame, pc, rest⟩ := ok
          have run : (machineStep i a).ms = none := by simpa [X86.Cpu.stopped] using active
          rw [← pc, ← run, ← frame] at rest
          exact follow (machineStep i a) (machineStep_eq i a live).symm active frame rest
      · contradiction

/-- A proof obligation over open terms. The parameters are free CPU
projections. The two evaluators share only the calling convention and the
result comparison. Neither side may cross a visible event. -/
def Check (f : Fn) (pc : Nat) (xs : Chunks) (fuel : Nat) (g : Solver.Binary.Graph) : Prop :=
  ∀ (cpu : X86.Cpu) (rt : Rt),
    let a := { cpu with ms := none, rip := BitVec.ofNat 64 pc }
    match Effect.enter f (arguments f a) rt with
    | none => False
    | some x => source (fun v => binary g f.ret.bits v
        (a.regs.get .rsp) xs.length a) fuel x

def Universal (file : File) (f : Fn) (pc : Nat) (xs : Chunks) : Prop :=
  Installed file f pc xs ∧
  ∃ img, parse file.bytes false = some img ∧
  ∀ a : X86.Cpu, a.stopped = false → a.rip.toNat = pc →
    X86.canonical (a.readMem .q (a.regs.get .rsp)) = true →
    ∀ rt, LinkedStack.AtEntry f (arguments f a) rt fun x =>
      ∀ before u, ∃ (ns : List Nat) (v : Nat), ns.length ≤ xs.length ∧
        Transferred f.ret.bits ns.length v (fun _ _ _ => True)
          (initial (load img before) a ns) (SSA.set u x)

theorem sound {file f pc xs fuel g} (link : Installed file f pc xs)
    (lift : Solver.Binary.lift (Solver.Binary.layout pc xs) = some g)
    (valid : Check f pc xs fuel g) : Universal file f pc xs := by
  obtain ⟨img, parsed, raw⟩ := link.2
  refine ⟨link, img, parsed, fun a live rip canon rt => ?_⟩
  have ok := valid a rt
  have eq : { a with ms := none, rip := BitVec.ofNat 64 pc } = a := by
    have run : a.ms = none := by simpa [X86.Cpu.stopped] using live
    rw [← rip, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← run]
  dsimp only at ok
  rw [eq] at ok
  split at ok
  · contradiction
  next x enter =>
    refine ⟨x, enter, fun before u => ?_⟩
    obtain ⟨v, t, code, halt, path⟩ := source_sound ok (SSA.set u x)
      (by simp [SSA.control, SSA.set, Effect.setControl])
    obtain ⟨ns, pos, len, exec⟩ := binary_sound lift
      (Solver.Binary.Control.bound_chunks (raw before)) live canon code
    obtain ⟨z, run, ret, out⟩ := exec (initial (load img before) a ns) rfl rfl rfl
    refine ⟨ns, v, len, transfer ⟨?_, ⟨t, ⟨_, path.2.choose_spec⟩, halt⟩, z, run, ret⟩⟩
    have empty : SSA.result (SSA.set u x) = none := by
      unfold Effect.enter at enter
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at enter
      obtain ⟨_, _, hx⟩ := enter
      cases hx
      simp [SSA.result, SSA.control, SSA.set, Effect.setControl]
    rw [← Nat.sub_add_cancel pos] at run
    exact align_return run empty (by simp [agree, out, SSA.result, halt]) path

/-- A matched return with a concrete execution and a transferred scalar
contract. The data frame is stated separately for each memory discipline. -/
def ObservedReturn (src : MachineSemantics (Effect.platform port))
    (w v : Nat) (s : System) (u : SSA.State) : Prop :=
  Alignment machine src (agree w) (fun _ _ _ => True) s u ∧
  ContractSatisfied (silent src) u ((SSA.summaryFor src).contract v u) ∧
  ContractSatisfied machine s (observed (output w) (fun _ => True)
    (fun x => ∀ y, x = some y → y = v) (fun _ _ => True) (fun _ => True))

theorem observed_return {src : MachineSemantics (Effect.platform port)} {w v s u}
    (rel : Alignment machine src (agree w) (fun _ _ _ => True) s u)
    (sat : ContractSatisfied (silent src) u ((SSA.summaryFor src).contract v u)) :
    ObservedReturn src w v s u :=
  ⟨rel, sat, transfer_observed (src := src) (w := w) (guardAt := fun _ _ _ => True)
    (pre := fun _ => True) (post := fun x => ∀ y, x = some y → y = v)
    (guarantee := fun _ _ => True) (safe := fun _ => True) rel (fun _ => trivial) sat⟩

namespace Load

/-- Sequential flat data memory. Only normal reads are internal here.
The handler uses the entry CPU's bytes at the address requested by SSA. -/
def resolve : Effect.Resolve := fun _ p _ => some p.toUInt64

def reply (m : X86.Mem) (p : PhysAddr) (n : Nat) : EffectResponse :=
  .word (UInt64.ofBitVec (m.readN p.toBitVec n))

def handle (m : X86.Mem) : Effect.Handler port := fun s _ req res l t =>
  ∃ p n, req = .load .normal p n .none ∧ res = reply m p n ∧ l = .tau ∧ t = s

def src (m : X86.Mem) := Effect.machine port resolve (handle m) 0

theorem deterministic (m : X86.Mem) (a : SSA.State) (l : Label) (b : SSA.State)
    (k : Label) (c : SSA.State) (x : (src m).step a l b) (y : (src m).step a k c) : b = c := by
  cases x <;> cases y <;> simp_all [handle] <;> grind

structure Object where
  name : String
  addr : Nat
  size : Nat
  table : Nat
  slot : Nat

def linked (file : File) (f : Fn) (obj : Option Object) : Bool :=
  match f.blocks, obj with
  | [⟨_, [⟨_, .load _ (.reg _) _⟩], _⟩], none => true
  | [⟨_, [⟨_, .load ty (.glob name) _⟩], _⟩], some o =>
    name == o.name && typeSize ty ≤ o.size &&
      file.symbol o.table o.slot o.addr o.size false (some name.toUTF8.data.toList)
  | _, _ => false

def runtime (obj : Option Object) : Rt :=
  { mem := Mem.empty, globalAddr := fun name =>
      match obj with
      | some o => if o.name == name then o.addr else symbolicGlobal name
      | none => symbolicGlobal name }

/-- Resolve the request before branching on a symbolic address. In a
runtime with no private blocks this is exactly the shared load rule. -/
def request (f : Effect.Frame) : Effect.Outcome :=
  match f.block.body with
  | ⟨dst, .load ty ptr _⟩ :: rest =>
    if f.rt.privateBlocks.isEmpty then
      match evalVal f.rt 64 ptr with
      | some p =>
        let n := typeSize ty
        if 0 < n && n ≤ 8 then
          .vis (.load .normal p.toUInt64 n .none) fun
            | .word v => Effect.resume f rest (f.rt.bindResult dst (.word (maskU ty.bits v.toNat)))
            | .poison => Effect.resume f rest (f.rt.bindResult dst .poison)
            | .faulted why => .faulted why
            | .unit => .faulted "missing word"
        else Effect.next resolve f
      | none => Effect.next resolve f
    else Effect.next resolve f
  | _ => Effect.next resolve f

theorem request_eq (f : Effect.Frame) : request f = Effect.next resolve f := by
  unfold request
  split <;> try rfl
  next dst ty ptr align rest body =>
    split <;> try rfl
    next empty =>
      split <;> try rfl
      next p val =>
        dsimp only
        split <;> try rfl
        next width =>
          have shared : Effect.privatePtr f.rt ptr = false := by
            simp [Effect.privatePtr, val, List.isEmpty_iff.mp empty]
          have external : Effect.internal f.rt (.load ty ptr align) = false := by
            cases ty <;> simp [Effect.internal, shared]
          simp [Effect.next, body, external, Effect.access, shared, val, width, resolve, guard]
          <;> first | rfl | (funext v; cases v <;> rfl)

/-- Execute the emitted load and return, rejecting other effects and faults. -/
def readReturn (m : X86.Mem) (x : Control) : Option Nat := do
  let .running f := x | none
  let .vis (.load .normal p n .none) k := request f | none
  let .running b := k (reply m p n) | none
  let .ret (.word v) := Effect.next resolve b | none
  return v

theorem readReturn_sound {m x v} (ok : readReturn m x = some v) (u : SSA.State)
    (ctrl : SSA.control u = x) :
    SSA.result u = none ∧ ∃ t, SSA.control t = .halted (.word v) ∧
      (silent (src m)).step u .tau t := by
  unfold readReturn at ok
  simp only [request_eq] at ok
  split at ok <;> try contradiction
  next f run =>
    split at ok <;> try contradiction
    next p n k req =>
      split at ok <;> try contradiction
      next b res =>
        split at ok <;> try contradiction
        next r ret =>
          cases ok
          let y := SSA.set u (.running b)
          have edge : (src m).step u .tau y := by
            unfold y
            rw [← res]
            exact .vis u u run _ k _ _ ctrl req ⟨p, n, rfl, rfl, rfl, rfl⟩
          exact ⟨by simp [SSA.result, ctrl], _, by simp [SSA.control, Effect.setControl],
            rfl, 2, .step edge (Steps.single (.ret y b (.word v)
              (by simp [y, SSA.set, Effect.setControl]) ret))⟩

def Check (f : Fn) (pc : Nat) (xs : Chunks) (obj : Option Object) (g : Solver.Binary.Graph) : Prop :=
  ∀ cpu : X86.Cpu,
    let a := { cpu with ms := none, rip := BitVec.ofNat 64 pc }
    match Effect.enter f (arguments f a) (runtime obj) with
    | some x =>
      match readReturn a.mem x with
      | some v => binary g f.ret.bits v (a.regs.get .rsp) xs.length a
      | none => False
    | none => False

def Universal (file : File) (f : Fn) (pc : Nat) (xs : Chunks) (obj : Option Object) : Prop :=
  Installed file f pc xs ∧ linked file f obj = true ∧
  ∃ img, parse file.bytes false = some img ∧
  ∀ a : X86.Cpu, a.stopped = false → a.rip.toNat = pc →
    X86.canonical (a.readMem .q (a.regs.get .rsp)) = true →
    LinkedStack.AtEntry f (arguments f a) (runtime obj) fun x =>
      ∀ before u, ∃ (ns : List Nat) (v : Nat) (z : System), ns.length ≤ xs.length ∧
        let s := initial (load img before) a ns
        ObservedReturn (src a.mem) f.ret.bits v s (SSA.set u x) ∧
        Run s (List.replicate ns.length .tau) z ∧ returned (a.regs.get .rsp) (target (arch s)) z

theorem sound {file f pc xs obj g} (link : Installed file f pc xs)
    (data : linked file f obj = true)
    (lift : Solver.Binary.lift (Solver.Binary.layout pc xs) = some g)
    (valid : Check f pc xs obj g) : Universal file f pc xs obj := by
  obtain ⟨img, parsed, raw⟩ := link.2
  refine ⟨link, data, img, parsed, fun a live rip canon => ?_⟩
  have ok := valid a
  have eq : { a with ms := none, rip := BitVec.ofNat 64 pc } = a := by
    have run : a.ms = none := by simpa [X86.Cpu.stopped] using live
    rw [← rip, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← run]
  dsimp only at ok
  rw [eq] at ok
  split at ok <;> try contradiction
  next x enter =>
    split at ok <;> try contradiction
    next v read =>
      refine ⟨x, enter, fun before u => ?_⟩
      obtain ⟨empty, t, halt, path⟩ := readReturn_sound read (SSA.set u x)
        (by simp [SSA.control, SSA.set, Effect.setControl])
      obtain ⟨ns, pos, len, exec⟩ := binary_sound lift
        (Solver.Binary.Control.bound_chunks (raw before)) live canon ok
      obtain ⟨z, run, ret, out⟩ := exec (initial (load img before) a ns) rfl rfl rfl
      refine ⟨ns, v, z, len, observed_return ?_ ?_, run, ret⟩
      · rw [← Nat.sub_add_cancel pos] at run
        exact align_return run empty (by simp [agree, out, SSA.result, halt]) path
      · exact SSA.validFor (deterministic a.mem) v _ trivial ⟨t, ⟨_, path.2.choose_spec⟩, halt⟩

end Load

namespace Spill

/-- One eight-byte push, then an arbitrary read-only suffix. The suffix
has to restore RSP and consume the original return address. -/
def pushed (a : X86.Cpu) (x : X86.Operand) (n : Nat) : X86.Cpu :=
  let pc := a.rip + BitVec.ofNat 64 n
  (a.push .q (a.readOperand .q pc x)).setRip pc

def Check (f : Fn) (pc : Nat) (xs : Chunks) (fuel : Nat) (g : Solver.Binary.Graph)
    (x : X86.Operand) : Prop :=
  ∀ (cpu : X86.Cpu) (rt : Rt),
    let a := { cpu with ms := none, rip := BitVec.ofNat 64 pc }
    match Effect.enter f (arguments f a) rt with
    | none => False
    | some c => source (fun v => binary g f.ret.bits v (a.regs.get .rsp)
        xs.tail.length (pushed a x (xs.headD []).length)) fuel c

def frame (s t : System) : Prop :=
  t.memory = s.memory ∧ LinkedStack.preserves ((arch s).isa.regs.get .rsp) 8
    (arch s).isa.mem (arch t).isa.mem

theorem frame_prefix {s t z tr} (edge : issue s = some (.tau, t))
    (slot : frame s t) (run : Run t tr z) :
    ∀ y, Reachable machine s y → frame s y := by
  rintro y ⟨ts, path⟩
  cases path with
  | refl => exact ⟨rfl, fun _ _ => rfl⟩
  | step first rest =>
    obtain ⟨_, rfl⟩ := unique edge _ _ first
    obtain ⟨⟨mem, data⟩, _⟩ := run.prefix_run rest
    exact ⟨mem.trans slot.1, data.symm ▸ slot.2⟩

def Universal (file : File) (f : Fn) (pc : Nat) (xs : Chunks) : Prop :=
  Installed file f pc xs ∧
  ∃ img, parse file.bytes false = some img ∧
  ∀ a : X86.Cpu, a.stopped = false → a.rip.toNat = pc →
    X86.canonical (a.readMem .q (a.regs.get .rsp)) = true →
    ∀ rt, LinkedStack.AtEntry f (arguments f a) rt fun x =>
      ∀ before u, ∃ (ns : List Nat) (v : Nat) (z : System), ns.length ≤ xs.length ∧
        let s := initial (load img before) a ns
        ObservedReturn SSA.source f.ret.bits v s (SSA.set u x) ∧
        (∀ y, Reachable machine s y → frame s y) ∧
        Steps machine s (List.replicate ns.length .tau) z ∧ widths z = [] ∧
        returned (a.regs.get .rsp) (target (arch s)) z

theorem sound {file f pc xs fuel g x} (link : Installed file f pc xs)
    (lift : Solver.Binary.lift (Solver.Binary.layout pc xs) = some g)
    (first : Solver.Binary.decode (xs.headD []) =
      some (.user ⟨.push .q x, (xs.headD []).length⟩) ∧
      (X86.Op.push .q x).lockIllegal = false)
    (valid : Check f pc xs fuel g x) : Universal file f pc xs := by
  cases xs with
  | nil => have := first.1; contradiction
  | cons bs rest =>
    obtain ⟨img, parsed, raw⟩ := link.2
    refine ⟨link, img, parsed, fun a live rip canon rt => ?_⟩
    have ok := valid a rt
    have eq : { a with ms := none, rip := BitVec.ofNat 64 pc } = a := by
      have run : a.ms = none := by simpa [X86.Cpu.stopped] using live
      rw [← rip, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← run]
    dsimp only at ok
    rw [eq] at ok
    split at ok <;> try contradiction
    next c enter =>
      refine ⟨c, enter, fun before u => ?_⟩
      obtain ⟨v, t, code, halt, path⟩ := source_sound ok (SSA.set u c)
        (by simp [SSA.control, SSA.set, Effect.setControl])
      let b := pushed a x bs.length
      have keep : LinkedStack.preserves (a.regs.get .rsp) 8 a.mem b.mem := by
        have h := LinkedStack.spill (base := a.regs.get .rsp) (off := -8) (z := .q)
          (slots := []) (peak := 8) (m := a.mem)
          (a.readOperand .q (a.rip + BitVec.ofNat 64 bs.length) x)
          (by decide +kernel) (by simp [LinkedStack.intact])
        simpa only [b, pushed, X86.Cpu.push, X86.Cpu.writeMem, X86.Cpu.setReg, X86.Cpu.setRip,
          show BitVec.ofNat 64 X86.Size.q.bytes = 8 from rfl, BitVec.sub_eq_add_neg] using h.1
      have saved : b.readMem .q (a.regs.get .rsp) = a.readMem .q (a.regs.get .rsp) :=
        LinkedStack.callerWord (by decide) keep
      obtain ⟨ns, pos, len, exec⟩ := binary_sound (a := b) lift
        (Solver.Binary.Control.bound_chunks (raw before)) live (saved.symm ▸ canon) code
      let s := initial (load img before) a (bs.length :: ns)
      let y := put s (retire (arch s) b) ns
      have cpu : (arch y).isa = b := rfl
      have edge : issue s = some (.tau, y) := by
        have fetched : fetch s.memory a.rip.toNat bs.length = bs := by
          rw [rip]
          have h := raw before
          simp only [List.flatten_cons, List.length_append] at h
          rw [← fetch_take _ _ _ (bs.length + rest.flatten.length) (by omega)]
          change (fetch (load img before) pc _).take _ = _
          rw [h, List.take_left]
        have e := issue_of_fetch (s := s) (ns := ns) rfl live fetched first.1 (.inl (by simp))
        have step : X86.step ⟨.push .q x, bs.length⟩ a = b := by
          simp only [X86.step, live, first.2, Bool.false_eq_true, ite_false]; rfl
        change issue s = some (.tau, put s (retire (arch s) (X86.step ⟨.push .q x, bs.length⟩ a)) ns) at e
        rwa [step] at e
      obtain ⟨z, run, ret, out⟩ := exec y rfl cpu rfl
      rw [saved] at ret
      have empty : SSA.result (SSA.set u c) = none := by
        unfold Effect.enter at enter
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at enter
        obtain ⟨_, _, hx⟩ := enter
        cases hx
        simp [SSA.result, SSA.control, SSA.set, Effect.setControl]
      refine ⟨bs.length :: ns, v, z, Nat.succ_le_succ len, observed_return ?_ ?_,
        frame_prefix edge ⟨rfl, keep⟩ run, ?_, run.terminal, ret⟩
      · refine .move ?_ trivial edge (unique edge) ⟨rfl, 0, .refl _⟩ ?_
        · simp [agree, empty, output, initial, widths]
        rw [← Nat.sub_add_cancel pos] at run
        exact align_return run empty (by simp [agree, out, SSA.result, halt]) path
      · exact SSA.valid v _ trivial ⟨t, ⟨_, path.2.choose_spec⟩, halt⟩
      · rw [List.length_cons, List.replicate_succ]
        exact .step edge run.steps

end Spill

open Lean Meta Elab Tactic

/-- Expose arithmetic on free register projections without unfolding
bit operations into their implementations. The kernel checks conversion
of the resulting proof back to the two original evaluators. -/
private def normalize : Nat → Expr → MetaM Expr
  | 0, _ => throwError "irreducible expression"
  | n+1, e => do
    let e ← whnfCore e
    if let .proj name idx obj := e then
      if let some r ← reduceProj? e then return ← normalize n r
      return mkProj name idx (← whnf obj)
    if e.isAppOfArity ``ite 5 then
      let args := e.getAppArgs
      let cond ← normalize n args[1]!
      if cond.hasFVar then
        return ← mkAppM ``ite #[cond, ← normalize n args[3]!, ← normalize n args[4]!]
      let dec ← whnf (mkApp2 (mkConst ``decide) args[1]! args[2]!)
      if dec.isAppOf ``Bool.true then return ← normalize n args[3]!
      if dec.isAppOf ``Bool.false then return ← normalize n args[4]!
    if e.isFVar || e.isRawNatLit then return e
    if !e.hasFVar then
      let ty ← whnf (← inferType e)
      if ty.isConstOf ``Nat then
        if let some v ← getNatValue? (← whnf e) then return mkNatLit v
      if ty.isAppOf ``BitVec then
        if let some w ← getNatValue? (← whnf ty.appArg!) then
          if let some v ← getNatValue? (← whnf (← mkAppM ``BitVec.toNat #[e])) then
            return toExpr (BitVec.ofNat w v)
      if ty.isConstOf ``Bool || ty.isConstOf ``X86.Size then return ← whnf e
    let fn := e.getAppFn
    if e.isAppOfArity ``decide 2 then return ← mkDecide (← normalize n e.appFn!.appArg!)
    if [``X86.Mem.readN, ``X86.Mem.readSize, ``X86.Mem.writeSize, ``maskU, ``BitVec.toNat, ``X86.Value.trunc, ``X86.Value.isZero, ``BitVec.ofNat,
        ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor,
        ``HShiftRight.hShiftRight, ``HShiftLeft.hShiftLeft, ``ite, ``decide, ``BEq.beq,
        ``OfNat.ofNat, ``HPow.hPow, ``LT.lt, ``LE.le, ``HDiv.hDiv, ``mask,
        ``Bool.not, ``Bool.or, ``Bool.and, ``Ne, ``Eq, ``bne, ``Complement.complement,
        ``X86.Value.msb, ``X86.Value.sext, ``X86.Value.sar, ``Int.fdiv, ``signedOf].contains (fn.constName?.getD .anonymous) then
      let mut args := e.getAppArgs
      let info ← getFunInfoNArgs fn args.size
      for i in [:args.size] do
        if info.paramInfo[i]!.isExplicit && !(← isType args[i]!) then
          args ← args.modifyM i (normalize n)
      return mkAppN fn args
    if let some r ← unfoldDefinition? e then return ← normalize n r
    return e

private def discharge (ctx : LocalContext) (hs : Array Expr) : Nat → Expr → MetaM Expr
  | 0, _ => throwError "expression depth exceeded"
  | n+1, p => do
    let t ← whnf p
    if t.isAppOf ``And then
      let a := t.appFn!.appArg!
      let b := t.appArg!
      return ← mkAppM ``And.intro #[← discharge ctx hs n a, ← discharge ctx hs n b]
    if let .forallE _ test body _ := t then
      let guard ← normalize 512 test
      return ← withLocalDeclD `branch guard fun h => do
        mkLambdaFVars #[h] (← discharge ctx (hs.push h) n body)
    if t.isConstOf ``False && !hs.isEmpty then
      let obligation ← mkForallFVars hs t
      let proof ← withLCtx ctx (← getLocalInstances) (mkFreshExprSyntheticOpaqueMVar obligation)
      return mkAppN proof hs
    let some (ty, x, y) := t.eq? | throwError "unsupported path"
    if !(← whnf ty).isConstOf ``Nat then
      if ← observing? (isDefEq x y) <&> (· == some true) then return ← mkEqRefl (← whnf y)
      if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) x y then return ← mkEqRefl (← whnf y)
      unless (← whnf ty).isAppOf ``BitVec do throwError "invalid frame or control edge"
    let conclusion ← mkEq (← normalize 512 x) (← normalize 512 y)
    let obligation ← mkForallFVars hs conclusion
    let proof ← withLCtx ctx (← getLocalInstances) (mkFreshExprSyntheticOpaqueMVar obligation)
    return mkAppN proof hs

elab "tv_reduce" : tactic => withMainContext do
  let goal ← getMainGoal
  let term ← discharge (← getLCtx) #[] 512 (← goal.getType)
  goal.assign term
  replaceMainGoal (← getMVars term).toList

theorem truncNat (z : X86.Size) (x : X86.Val) :
    (X86.Value.trunc z x).toNat = x.toNat % 2^z.bits := by
  rw [X86.Value.trunc, BitVec.toNat_and,
    show z.mask.toNat = 2^z.bits - 1 by cases z <;> decide, Nat.and_two_pow_sub_one_eq_mod]

theorem zeroTest (z : X86.Size) (x : X86.Val) :
    X86.Value.isZero z x = decide (x.toNat % 2^z.bits = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [X86.Value.isZero, ← BitVec.toNat_inj, truncNat]

theorem lowSub (z : X86.Size) (x y : X86.Val) :
    X86.Value.isZero z (X86.Value.trunc z (x - y)) =
      decide (x.toNat % 2^z.bits = y.toNat % 2^z.bits) := by
  rw [zeroTest, truncNat, Nat.mod_mod, BitVec.toNat_sub,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (show z.bits ≤ 64 by cases z <;> decide))]
  have hy := BitVec.isLt y
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, decide_eq_true_iff]
  cases z <;> simp only [X86.Size.bits] <;> omega

theorem signBit (z : X86.Size) (x : X86.Val) :
    X86.Value.msb z x = decide (2^(z.bits-1) ≤ x.toNat % 2^z.bits) := by
  have eq : X86.Value.msb z x = (x.setWidth z.bits).msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
    cases z <;> rfl
  rw [eq, BitVec.msb_eq_decide, BitVec.toNat_setWidth]

theorem extend (z : X86.Size) (x : X86.Val) :
    X86.Value.sext z x = (x.setWidth z.bits).signExtend 64 := by
  have eq : X86.Value.msb z x = (x.setWidth z.bits).msb := by
    rw [signBit, BitVec.msb_eq_decide, BitVec.toNat_setWidth]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, X86.Value.sext, eq]
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_setWidth]
  have bit : z.mask[i] = decide (i < z.bits) := by rw [← BitVec.getLsbD_eq_getElem, X86.Size.mask_getLsbD]
  split <;> rename_i h <;> by_cases low : i < z.bits <;> simp [X86.Value.trunc, bit, low, h, hi]

theorem signedWidth (z : X86.Size) (x : X86.Val) :
    (x.setWidth z.bits).toInt = signedOf z.bits (maskU z.bits x.toNat) := by
  rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, BitVec.toNat_setWidth]
  simp [signedOf, maskU, ← Nat.not_lt]
  rfl

theorem lowSigned (z : X86.Size) (y : X86.Val) :
    y.toNat % 2^z.bits = mask z.bits y.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  split <;> cases z <;> simp [mask, X86.Size.bits] <;> omega

theorem signExtension (z sm : X86.Size) (x : X86.Val) :
    (X86.Value.trunc z (X86.Value.sext sm x)).toNat =
      mask z.bits (signedOf sm.bits (maskU sm.bits x.toNat)) := by
  rw [truncNat, lowSigned, extend, BitVec.toInt_signExtend_of_le (by cases sm <;> decide), signedWidth]

theorem subOffset (x k b : Nat) (h : b ≤ k) : x + k - b = k - b + x := by omega

theorem maskBound (z : X86.Size) (x : Int) :
    mask z.bits x % 2^z.bits = mask z.bits x := by
  apply Nat.mod_eq_of_lt
  cases z <;> simp [mask, X86.Size.bits] <;> omega


theorem xorOnes {w : Nat} (x : BitVec w) (k : Nat) (h : k = 2^w - 1) :
    x ^^^ BitVec.ofNat w k = ~~~x := by
  subst k
  have eq : BitVec.ofNat w (2^w - 1) = BitVec.allOnes w := by
    rw [BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_allOnes, Nat.mod_eq_of_lt]
    have := Nat.two_pow_pos w
    omega
  rw [eq]
  exact BitVec.xor_allOnes

theorem arithmeticShift (z : X86.Size) (x : X86.Val) (n : Nat) :
    (X86.Value.sar z x n).toNat =
      mask z.bits ((signedOf z.bits (maskU z.bits x.toNat)).fdiv (2^n)) := by
  have same : X86.Value.signExt z x = X86.Value.sext z x := rfl
  rw [X86.Value.sar, truncNat, lowSigned, same, extend, BitVec.toInt_sshiftRight,
    BitVec.toInt_signExtend_of_le (by cases z <;> decide), signedWidth, Int.shiftRight_eq_div_pow]
  simp [Int.fdiv_eq_ediv, Int.pow_nonneg (by decide : (0 : Int) ≤ 2)]

theorem offsetBV {w : Nat} (a : BitVec w) (k : Nat) : a + BitVec.ofNat w k = BitVec.ofNat w k + a := BitVec.add_comm ..

theorem reduceOffset (x k m : Nat) (_h : m ≤ k) (_pos : 0 < m) :
    (k + x) % m = (k % m + x) % m := by
  exact (Nat.mod_add_mod ..).symm

theorem pointerWord (x : X86.Val) : BitVec.ofNat 64 (maskU 64 x.toNat) = x := by
  rw [maskU, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

macro "tv_simp" : tactic => `(tactic|
  (simp (config := { failIfUnchanged := false }) only [BitVec.reduceAdd]
   <;> simp (config := { failIfUnchanged := false }) only [↓ lowSub, ↓ BitVec.sub_add_cancel, offsetBV, ↓ signExtension, readBack, pointerWord]
   <;> simp (config := { failIfUnchanged := false }) (disch := decide) only [subOffset, xorOnes]
   <;> simp (config := { failIfUnchanged := false }) only [↓ maskBound, arithmeticShift,
     X86.Mem.readSize, X86.Size.bytes, zeroTest, maskU, signBit, extend, signedOf, BitVec.toNat_signExtend,
     BitVec.toNat_setWidth, BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.toNat_not,
     BitVec.xor_self, BitVec.and_self, BitVec.zero_and, BitVec.zero_or, BitVec.add_zero,
     BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.zero_add, BitVec.mul_one, truncNat, BitVec.toNat_and, BitVec.toNat_or,
     BitVec.toNat_xor, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
     BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, X86.Size.bits, Nat.mod_mod,
     Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.and_mod_two_pow, Nat.or_mod_two_pow,
     Nat.xor_mod_two_pow, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod,
     Nat.mul_mod_mod]
   <;> simp (config := { failIfUnchanged := false }) (disch := decide) only [Nat.mod_mod_of_dvd, Nat.mod_mod_of_dvd']
   <;> simp (config := { failIfUnchanged := false }) [Nat.and_comm, Nat.or_comm, truncNat, X86.Size.bits, Word]
   <;> simp (config := { failIfUnchanged := false }) (disch := decide) only [reduceOffset]
   <;> simp (config := { failIfUnchanged := false })))

/-- Check each pair of feasible paths. Equality is a kernel obligation
on the original semantics, including any poison and width checks. -/
macro "tv_symbolic" : tactic => `(tactic|
  (intro cpu
   try intro rt
   tv_reduce
   all_goals intros
   all_goals tv_simp
   all_goals repeat' split
   all_goals first
     | rfl
     | (simp_all [Word, lowSub, zeroTest, truncNat, X86.Size.bits, maskU, mask,
           BitVec.and_self, Nat.and_comm, Nat.or_comm] <;>
          first | omega | exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide))
     | omega))
end Symbolic

theorem transfer_readonly {w n v guardAt s u} (proof : Transferred w n v guardAt s u)
    {t} (reach : Reachable machine s t) : same s t :=
  (proof.2.2.1.reachPost t reach).1

theorem transfer_step_bound {w n v guardAt s u} (proof : Transferred w n v guardAt s u) :
    (∀ tr t, Steps machine s tr t → tr.length ≤ n) ∧
    ∃ z, Steps machine s (List.replicate n .tau) z ∧ widths z = [] ∧
      returned ((arch s).isa.regs.get .rsp) (target (arch s)) z :=
  ⟨fun tr t path => (proof.2.2.1.traceOk tr t path).1, proof.2.2.2⟩

end Solver.Certificate.Translation
