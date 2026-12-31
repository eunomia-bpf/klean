import EnvSpec.Asm
import CompCert.Cfrontend.Csyntax

/-!
`EF_inline_asm` contracts in `EnvSpec`: an asm text maps to an ISA-level state
relation; `AsmEnv.discharges` is the discharge predicate a C inline-asm site
must satisfy.
-/
namespace Klean.Isa

open CompCert EnvSpec

/-- A contract of the environment discharges an inline-asm text when the
environment has a model for it. -/
def asmDischarges (E : EnvSpec.AsmEnv) (text : String) : Prop :=
  ∃ c, E.find? text = some c

theorem asmDischarges_of_find {E : EnvSpec.AsmEnv} {text : String} {c : AsmContract}
    (h : E.find? text = some c) : asmDischarges E text := ⟨c, h⟩

/-- A found contract implies `AsmEnv.discharges` for the empty clobber list. -/
theorem env_discharges_of_find {E : EnvSpec.AsmEnv} {text : String} {c : AsmContract}
    (h : E.find? text = some c) : E.discharges text [] := ⟨c, h⟩

end Klean.Isa
