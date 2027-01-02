import Solver.Llvm.Effect

/-! Shared control projection for per-invocation SSA contracts. -/
namespace Solver.EndToEnd.SSA
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

def targets : Term → List String
  | .br t => [t]
  | .cbr _ t e => [t, e]
  | .switch _ d cs => d :: cs.map Case.target
  | .callbr _ t e => [t, e]
  | _ => []

theorem jump {rt : Rt} {ty : Ty} {term : Term} {dest : String}
    (h : finish rt ty term = some (.jump dest)) : dest ∈ targets term := by
  cases term with
  | ret v =>
    cases v with
    | none => simp [finish] at h
    | some v => cases value : evalScalar rt ty.bits v <;> simp [finish, value] at h
  | cbr cond t e =>
    cases value : evalVal rt 1 cond <;> simp [finish, value] at h
    split at h <;> simp [targets, ← h]
  | switch v d cs =>
    cases value : evalVal rt 64 v with
    | none => simp [finish, value] at h
    | some w =>
      cases found : cs.find? (fun c => mask 64 c.value == w) with
      | none => simp [finish, value, found] at h; simp [targets, h]
      | some c =>
        simp [finish, value, found] at h
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨c, List.mem_of_find?_eq_some found, h⟩)
  | _ => simp [finish, failure] at h <;> simp [targets, h]

/-- LLVM intrinsics that write no memory: address queries, named register
access, a cache hint and trap markers. A register write changes no RAM or MMIO,
and the returning machine already lets such a call change only its result
register. The names are exact, so another overload stays excluded. -/
def writeFree : List String :=
  ["llvm.returnaddress", "llvm.frameaddress.p0", "llvm.prefetch.p0", "llvm.trap",
    "llvm.debugtrap", "llvm.ubsantrap", "llvm.donothing",
    "llvm.read_register.i32", "llvm.read_register.i64",
    "llvm.write_register.i32", "llvm.write_register.i64"]

/-- A call with no own effect to account for before it returns. Inline assembly
and other LLVM intrinsics are effects of the calling function, so they are
excluded. The exceptions are the `writeFree` intrinsics, lifetime markers and a
blank assembly template, which execute no instruction that writes. -/
def external (c : Call) : Bool :=
  match c.callee with
  | .fn n => !"llvm.".toList.isPrefixOf n.toList || writeFree.contains n ||
      (lifetimeMarker c).isSome
  | .indirect _ => true
  | .asm t _ => t.toList.all Char.isWhitespace

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}
  {s t : System p d} {l : Label}

def selected (b : Binding) (c : CpuId) (s : System p d) (l : Label) (t : System p d) :=
  Step (DMA.platform p d) (Hardware.resolve b s c) (Handle p d b) c s l t

/-- Raw hardware and all other CPUs preserve the selected control.
A label alone does not identify an LLVM step. -/
theorem frame (step : Interleave p d b s l t) (i : CpuId) :
    (t.cpus i).control = (s.cpus i).control ∨ selected b i s l t := by
  cases step with
  | hardware h => exact .inl (DMA.control_frame (base := platform p) (d := d) h i (s.cpus i).control).1
  | cpu j _ h =>
    by_cases eq : i = j
    · subst j
      exact .inr h
    left
    cases h with
    | tau | ret => simp [setControl, eq]
    | vis u _ _ _ _ _ _ _ handled =>
      simp only [setControl, ite_eq_right eq]
      rcases Handle.refines handled with hw | ⟨same, _⟩
      · exact (DMA.control_frame (base := platform p) (d := d) hw i (s.cpus i).control).1
      · rw [same]

end Solver.EndToEnd.SSA
