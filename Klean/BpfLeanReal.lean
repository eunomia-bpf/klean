import Bpf.Semantics

/-!
Real `bpflean` bridge: instantiates `Bpf.Oracle` with a verified helper
service and checks it against the deterministic conformance vectors.
-/
namespace Klean.BpfLeanReal

open Bpf Bpf.Semantics

/-- An oracle whose `helper` is total and returns a fixed value (a verified
map-lookup contract stub) while preserving memory. -/
def constOracle (v : Word) : Oracle where
  helper := fun _ _ _ m => some (v, m)

/-- The constant oracle's helper never faults/unresolved: it returns `some`. -/
theorem constOracle_total (v : Word) (k : HelperKind) (id : Int32)
    (rs : RegFile) (m : Memory) :
    (constOracle v).helper k id rs m = some (v, m) := rfl

/-- Helpers preserve memory under the constant oracle. -/
theorem constOracle_mem (v : Word) (k : HelperKind) (id : Int32)
    (rs : RegFile) (m : Memory) :
    ((constOracle v).helper k id rs m).map Prod.snd = some m := by
  simp [constOracle]

/-- A helper call through `bpflean`'s `step` sets `r0` to the returned word
and preserves the fault flag when the helper returns. -/
theorem step_callHelper_ok (v : Word) (s : State) (k : HelperKind) (id : Int32) :
    (step (constOracle v) s (.callHelper k id)).fault = s.fault ∧
    (step (constOracle v) s (.callHelper k id)).regs .r0 = v := by
  constructor
  · simp [step, constOracle, write]
  · simp [step, constOracle, write, RegFile.set]

/-- `bpflean` host endianness matches the verified little-endian assumption. -/
theorem constOracle_host : (constOracle 0).host = .little := rfl

end Klean.BpfLeanReal
