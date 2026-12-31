import Solver.Core
import Solver.Llvm.Semantics

namespace Klean.Llvm.Effect
open Solver.Core

/-- The current block holds its unexecuted suffix. -/
structure Frame where
  fn : Fn
  block : Block
  rt : Rt

inductive Control where
  | running (frame : Frame)
  | halted (value : Scalar)
  | faulted (reason : String)

def enter (f : Fn) (args : List Word) (r : Rt) : Option Control := do
  let b ← f.blocks.find? (fun b => b.label == "entry")
  return .running ⟨f, b, entryState f args r⟩

/-- A block pointer is never cast to a physical address. The embedding
supplies translation and checks the extent of the entire access. -/
abbrev Resolve := Rt → Word → Nat → Option PhysAddr
abbrev Outcome := LocalOutcome Control Scalar

def fault (why : String) : Outcome :=
  .vis (.fault why) (fun _ => .faulted why)

def resume (f : Frame) (rest : List Stmt) (r : Rt) : Control :=
  .running { f with rt := r, block := { f.block with body := rest } }

def access (resolve : Resolve) (r : Rt) (ty : Ty) (ptr : Val) :
    Option (PhysAddr × Nat) := do
  let p ← evalVal r 64 ptr
  let w := typeSize ty
  guard (0 < w && w ≤ 8)
  return (← resolve r p w, w)

/-- Pure steps share the scalar interpreter. Shared memory and calls suspend
until a response arrives. Poison memory requires a richer handler than the
word-only Core interface, so such stores report an explicit unsupported case. -/
def next (resolve : Resolve) (f : Frame) : Outcome :=
  let r := f.rt
  match f.block.body with
  | [] =>
    match f.block.term with
    | .callbr .. => fault "unsupported callbr"
    | term =>
      match finish r f.fn.ret term with
      | none => fault "invalid terminator"
      | some (.done x) => .ret x
      | some (.jump label) =>
        match f.fn.blocks.find? (fun b => b.label == label) with
        | none => fault "missing target"
        | some b => .tau (.running ⟨f.fn, b, { r with pred := f.block.label }⟩)
  | st :: rest =>
    let cont := resume f rest
    let reply (ty : Option Ty) : EffectResponse → Control
      | .faulted why => .faulted why
      | .unit => if ty.isNone then cont r else .faulted "missing word"
      | .word v =>
        match ty with
        | some t => cont (r.bindResult st.result (.word (maskU t.bits v.toNat)))
        | none => .faulted "expected unit"
    match st.body with
    | .load ty ptr _ =>
      match access resolve r ty ptr with
      | some (pa, w) => .vis (.load .normal pa w .none) (reply (some ty))
      | none => fault "invalid load"
    | .store ty ptr v _ =>
      match access resolve r ty ptr, evalScalar r ty.bits v with
      | some (pa, w), some (.word x) =>
        .vis (.store .normal pa w (maskU ty.bits x).toUInt64 .none) (reply none)
      | _, some .poison => fault "unsupported poison store"
      | _, _ => fault "invalid store"
    | .call c =>
      match c.callee with
      | .fn n => .vis (.call n) (reply c.ret)
      | _ => fault "unsupported call target"
    | i =>
      match applyInstr r st.result i with
      | some t => .tau (cont t)
      | none => fault "invalid instruction"

abbrev platform (p : Platform) : Platform := { p with ControlState := Control }
abbrev State (p : Platform) := MachineState (platform p)

def setControl {p : Platform} (s : State p) (c : CpuId) (t : Control) : State p :=
  { s with cpus := fun i => if i = c then { s.cpus i with control := t } else s.cpus i }

/-- A handler can inspect arguments, update memory and emit a machine label.
Its correspondence to a target ABI and memory discipline is a separate obligation. -/
abbrev Handler (p : Platform) :=
  State p → CpuId → EffectRequest → EffectResponse → Label → State p → Prop

inductive Step (p : Platform) (resolve : Resolve) (handle : Handler p) (c : CpuId) :
    State p → Label → State p → Prop where
  | tau (s : State p) (f : Frame) (t : Control)
      (pc : (s.cpus c).control = .running f) (h : next resolve f = .tau t) :
      Step p resolve handle c s .tau (setControl s c t)
  | ret (s : State p) (f : Frame) (v : Scalar)
      (pc : (s.cpus c).control = .running f) (h : next resolve f = .ret v) :
      Step p resolve handle c s .tau (setControl s c (.halted v))
  | vis (s u : State p) (f : Frame) (req : EffectRequest) (k : EffectResponse → Control)
      (response : EffectResponse) (l : Label)
      (pc : (s.cpus c).control = .running f) (h : next resolve f = .vis req k)
      (handled : handle s c req response l u) :
      Step p resolve handle c s l (setControl u c (k response))

def machine (p : Platform) (resolve : Resolve) (handle : Handler p) (c : CpuId) :
    MachineSemantics (platform p) := ⟨Step p resolve handle c⟩

/-- Forget the surrounding machine state. A local proof must cover every
response allowed by the abstract effect contract. -/
def project (p : Platform) (resolve : Resolve) (handle : Handler p) (c : CpuId)
    (allowed : EffectRequest → EffectResponse → Label → Prop)
    (sound : ∀ s req res l u, handle s c req res l u → allowed req res l) :
    ForwardSim (machine p resolve handle c)
      (machine p resolve (fun s _ req res l u => allowed req res l ∧ u = s) c) some where
  rel s t := (s.cpus c).control = (t.cpus c).control
  sim s l u t eq hs := by
    cases hs with
    | tau f x pc h =>
      exact ⟨_, Steps.single (M := machine p resolve _ c)
        (.tau t f x (eq.symm.trans pc) h), by simp [setControl]⟩
    | ret f x pc h =>
      exact ⟨_, Steps.single (M := machine p resolve _ c)
        (.ret t f x (eq.symm.trans pc) h), by simp [setControl]⟩
    | vis u f req k res l pc h handled =>
      refine ⟨_, Steps.single (M := machine p resolve _ c)
        (.vis t t f req k res l (eq.symm.trans pc) h ⟨sound s req res l u handled, rfl⟩), ?_⟩
      simp [setControl]

end Klean.Llvm.Effect
