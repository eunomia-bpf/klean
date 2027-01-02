import EnvSpec.Provenance
/-!
Generic helpers for the Linux-kernel contract pack.

The pack's symbol names and prose live in a declarative manifest
(`usecases/linux/packs/envspec-linux-kernel.manifest`), not in Lean source.
Use `Klean.Frontend.Contracts.loadLibrary` to parse that manifest into a `Library`.
-/
namespace EnvSpec
namespace LinuxKernel

/-- Build an inferred (assumed) contract for a map-lookup wrapper. -/
def inferredLookup (name : String) : Contract :=
  Contract.inferred name "returns a live value while the map lock is held" "call-site shape"

end LinuxKernel
end EnvSpec
