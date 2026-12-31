import Klean.Isa
import Klean.AxiomGate

/-! Exact bindings for two different lowerings of the same C function. -/
open EnvSpec Klean.Isa.IsaDischarge Lean

deriving instance FromJson for Asm.Kind
deriving instance FromJson for Asm.Site
deriving instance FromJson for Asm.Key

def swap (arch text : String) (clobbers : List String) : Asm.Key :=
  ⟨"examples/asm/ops.c", "swap_bytes", {
    block := "entry", index := 0, result := none, callbr := false, successors := []
    triple := arch ++ "-unknown-linux-gnu", kind := .unknown, text
    flags := ["sideeffect"], signature := "void", operands := [], clobbers
    constraints := String.intercalate "," (clobbers.map fun c => "~{" ++ c ++ "}")
  }⟩

def xKey := swap "x86_64" "bswapq %rax" ["rax", "dirflag", "fpsr", "flags"]
def aKey := swap "aarch64" "rev x0, x1" ["x0"]

def xSwap : AsmContract := .x86 ⟨.bswap .q .rax, 3⟩ [] _ (bswap .rax 3)
def aSwap : AsmContract := .arm64 0xdac00c20 _ armRev

def bindings : AsmEnv := ⟨[(xKey, xSwap), (aKey, aSwap)]⟩

theorem x86_swap : bindings.discharges xKey xSwap := by
  apply discharges_of_find
  rfl

theorem arm_swap : bindings.discharges aKey aSwap := by
  apply discharges_of_find
  rfl

#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``x86_swap, ``arm_swap] do
    unless Klean.constantOk env n do throwError m!"invalid proof for {n}"

#guard (bindings.classify xKey .x86TSO matches .PrivAsmTCB .x86TSO)
#guard ((AsmEnv.mk [(aKey, xSwap)]).classify aKey .sequential matches .PrivAsmTCB .unresolved)
#guard ((AsmEnv.mk [(xKey, aSwap)]).classify xKey .sequential matches .PrivAsmTCB .unresolved)

def staleKeys : List Asm.Key :=
  [{ xKey with source := "other.c" }, { xKey with function := "other" }] ++
  (let s := xKey.site
   [{ s with block := "next" }, { s with index := 1 }, { s with text := "bswapq %rbx" },
    { s with triple := "x86_64-linux-gnu" }, { s with signature := "i64" },
    { s with constraints := "~{rbx}" }, { s with clobbers := [] },
    { s with flags := [] }, { s with operands := ["i64 0"] }]).map fun s => { xKey with site := s }

#guard staleKeys.all fun key => bindings.find? key |>.isNone

-- Even an explicit binding of the right architecture cannot discharge these.
def forcedTrust (key : Asm.Key) (contract : AsmContract) (text : String)
    (reason : PrivAsm) : Bool :=
  let k := { key with site := { key.site with text } }
  let env : AsmEnv := ⟨[(k, contract)]⟩
  env.obligations [k] .sequential == [(k, reason)]

#guard [("cli", .cli), ("sti", .sti), ("mfence", .mfence), ("rdmsr", .rdmsr),
  ("WRMSR", .wrmsr)].all fun (op, why) => forcedTrust xKey xSwap op why
#guard [("dmb ish", .dmb), ("dsb sy", .dsb), ("isb", .isb)].all fun (op, why) =>
  forcedTrust aKey aSwap op why

def checkSite (key : Asm.Key) : IO Unit := do
  let result := bindings.classify key .sequential
  match key.function, result with
  | "barrier", .CompilerBarrier =>
    let bad := { key with site := { key.site with clobbers := [] } }
    unless bindings.classify bad .sequential matches .PrivAsmTCB .unresolved do
      throw (IO.userError "missing memory clobber accepted")
  | "swap_bytes", .IsaDischarged _ => pure ()
  | "fence", .PrivAsmTCB why =>
    unless why == (if key.site.triple.startsWith "x86_64-" then .mfence else .dmb) do
      throw (IO.userError "incorrect fence boundary")
  | _, _ => throw (IO.userError s!"unexpected classification for {repr key}")

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut keys : List Asm.Key := []
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let json ← IO.ofExcept (Json.parse line)
    let key : Asm.Key ← IO.ofExcept (fromJson? json)
    checkSite key
    keys := key :: keys
  for arch in [xKey.site.triple, aKey.site.triple] do
    let names := (keys.filter (·.site.triple == arch)).map (·.function)
    unless names.mergeSort == ["barrier", "fence", "swap_bytes"] do
      throw (IO.userError s!"unexpected sites for {arch}: {names}")
  let trusted := bindings.obligations keys.reverse .sequential
  unless trusted.map Prod.snd == [.mfence, .dmb] do
    throw (IO.userError s!"unexpected trust assumptions {repr trusted}")
  IO.println "Checked two compiler barriers, two ISA contracts and two trusted fences"
