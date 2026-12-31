import Klean.AxiomGate
import Klean.Frontend.Flow
import Klean.Isa.AsmContract
/-!
Negative selftest for `AxiomGate`: violating theorems must be rejected.
-/
namespace Klean
namespace AxiomSelftest

theorem ok_standard : 1 + 1 = 2 := rfl

theorem bad_sorry : 1 = 1 := by sorry

theorem bad_native : 1 + 1 = 2 := by native_decide

axiom badAx : 2 = 2
theorem bad_custom : 2 = 2 := badAx
def indirect : { n : Nat // n = 2 } := ⟨2, bad_custom⟩

opaque bad_opaque : Nat := 3

end AxiomSelftest
end Klean

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let cs := [
    (``Klean.AxiomSelftest.ok_standard, true, "standard theorem"),
    (``Klean.AxiomSelftest.bad_sorry, false, "sorryAx"),
    (``Klean.AxiomSelftest.bad_native, false, "native evaluation"),
    (``Klean.AxiomSelftest.bad_custom, false, "custom axiom"),
    (``Klean.AxiomSelftest.indirect, false, "helper definition")]
  let mut ok := true
  for (c, expectedPass, why) in cs do
    let (pass, axs, bad) := Klean.checkConstant env c
    IO.println s!"{c}: pass={pass} bad={bad} axs={axs}"
    if pass != expectedPass then
      IO.println s!"FAIL {c}: expected pass={expectedPass} ({why})"
      ok := false
  let missing := `Klean.AxiomSelftest.absent
  let batch := [``Klean.AxiomSelftest.ok_standard, missing, ``Klean.AxiomSelftest.indirect]
  unless Klean.badAxiomsOf env batch == #[missing, ``Klean.AxiomSelftest.badAx] do
    throwError "Batch audit lost a missing name or a transitive dependency"
  for n in Klean.allowedAxioms do
    unless Klean.checkConstant env n == (true, #[n], #[]) do
      throwError "Expected to accept and report {n}"
  let missingRejected ← try
    discard <| Klean.auditProofModules [missing]
    pure false
  catch _ => pure true
  unless missingRejected do throwError "Accepted a missing proof module"
  -- vacuity selftest
  let triv : Expr := mkConst ``True
  let fals : Expr := mkConst ``False
  let real : Expr := mkConst ``Nat
  if !(Klean.isTriviallyTrue triv) then IO.println "FAIL True post"; ok := false
  if (Klean.isTriviallyTrue real) then IO.println "FAIL Nat post is not true"; ok := false
  if !(Klean.isTriviallyFalse fals) then IO.println "FAIL False pre"; ok := false
  if (Klean.specNonVacuous fals triv) then IO.println "FAIL vacuous spec"; ok := false
  if !(Klean.specNonVacuous (mkConst ``Nat) (mkConst ``Nat)) then IO.println "FAIL ok spec"; ok := false
  -- forbidden-token scan
  if Klean.scanForbidden "theorem a := by bv_decide" != ["bv_decide"] then
    IO.println "FAIL bv_decide scan"; ok := false
  if Klean.scanForbidden "theorem a := rfl -- sorry" != [] then
    IO.println "FAIL comment scan"; ok := false
  if Klean.scanForbidden "theorem a := by native_decide" != ["native_decide"] then
    IO.println "FAIL native_decide scan"; ok := false
  if !Klean.scanOpaque "opaque foo : Nat := 1" then
    IO.println "FAIL opaque scan"; ok := false
  if Klean.scanOpaque "def foo : Nat := 1" then
    IO.println "FAIL opaque scan false pos"; ok := false
  if !ok then throwError "AxiomSelftest failed"
  IO.println "AxiomSelftest passed"

open Lean Klean.Isa.IsaDischarge in
#eval show CoreM Unit from do
  let env ← getEnv
  let statements := [
    ``x86_one, ``x86_append, ``emptyMemoryClobber, ``arm64_step,
    ``x86LockRmw, ``x86LockXadd, ``x86LockCmpxchg, ``illegalLockBt,
    ``gsRmw, ``preemptInc, ``preemptDec, ``preemptAdd, ``preemptSub,
    ``gsAddImm, ``gsSubImm, ``preemptRead,
    ``ripLea, ``bswap, ``bitTest, ``bsf, ``bsr, ``scanResult,
    ``armNop, ``armAdd, ``armEor, ``armRev, ``armLdr, ``armStr, ``armYieldUnsupported,
    ``EnvSpec.AsmEnv.exact_binding, ``EnvSpec.AsmEnv.binding_of_discharge,
    ``EnvSpec.AsmEnv.compiler_barrier, ``EnvSpec.AsmEnv.trusted_not_discharged,
    ``EnvSpec.AsmEnv.tso, ``EnvSpec.AsmEnv.mem_obligations]
  for n in statements do
    let (ok, _, bad) := Klean.checkConstant env n
    unless ok do throwError m!"ISA audit failed for {n} with {bad}"
  IO.println s!"AxiomGate ok ({statements.length} ISA statements)"

open Lean Klean.Flow Klean.Frontend.Flow in
#eval show CoreM Unit from do
  let env ← getEnv
  unless Klean.constantOk env ``EnvSpec.Flow.check_sound do
    throwError "Flow guard soundness audit failed"
  -- The base CFG stays balanced when the guard moves after the release.
  -- Both inference and certificate replay must reject that ordering.
  let graph : Cfg := ⟨2, 0, [(0, 1)], [(0, "req:item"), (0, "rel:item"), (1, "ret")]⟩
  let entry := ["item"]
  let .ok inv := inferInv graph entry [] | throwError "Expected a valid handoff"
  unless EnvSpec.Flow.check graph inv entry [] do throwError "Handoff replay failed"
  let late := { graph with actions := [(0, "rel:item"), (1, "req:item"), (1, "ret")] }
  unless checkInvE late inv entry [] do throwError "Expected the same balance"
  if EnvSpec.Flow.check late inv entry [] || (inferInv late entry []).isOk then
    throwError "Accepted a guard after release"
  IO.println "Flow guard checks passed"
