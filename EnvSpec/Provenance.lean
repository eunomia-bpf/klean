/-!
External-symbol specification vocabulary with explicit provenance.

A contract is either `verified` (proved against a model in this repository) or
`assumed` (an external assumption, flagged unverified until locked). Inferred
assumptions default to `assumed` and carry their source.
-/
namespace EnvSpec

/-- How a contract is justified. -/
inductive Provenance where
  | verified
  | assumed (reason : String)
  deriving DecidableEq, Repr

/-- A tagged external-symbol contract. -/
structure Contract where
  /-- symbol name, e.g. `malloc`, `kmalloc` -/
  symbol : String
  /-- short informal summary of the guarantee -/
  summary : String
  /-- whether the guarantee is proved or assumed -/
  provenance : Provenance
  deriving DecidableEq, Repr

/-- `true` only for contracts that are proved rather than assumed. -/
def Contract.isVerified (c : Contract) : Bool :=
  match c.provenance with
  | .verified => true
  | .assumed _ => false

/-- Infer a contract with no explicit proof as `assumed`, recording the source. -/
def Contract.inferred (symbol summary : String) (source : String) : Contract :=
  ⟨symbol, summary, .assumed s!"inferred from {source}"⟩

/-- A library of contracts; names must be distinct. -/
structure Library where
  name : String
  contracts : List Contract

/-- Look up a contract by symbol. -/
def Library.find? (L : Library) (sym : String) : Option Contract :=
  L.contracts.find? (fun c => c.symbol == sym)

/-- Every contract in the library is verified. -/
def Library.allVerified (L : Library) : Bool :=
  L.contracts.all Contract.isVerified

/-- Names of contracts still assumed (unverified). -/
def Library.assumedSymbols (L : Library) : List String :=
  (L.contracts.filter (fun c => !c.isVerified)).map Contract.symbol

end EnvSpec
