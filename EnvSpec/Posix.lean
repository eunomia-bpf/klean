import EnvSpec.Provenance
/-!
POSIX / libc external-symbol contracts.

`malloc` and `free` are bounded-allocation helpers. `malloc(n)` returns either
`NULL` or a fresh writable block of `n` bytes; `free(p)` releases a live block at
most once. Bounds helpers are pure.
-/
namespace EnvSpec
namespace Posix

def malloc : Contract :=
  ⟨"malloc",
   "returns NULL or a fresh block with `n` writable, uninitialised bytes; never aliases a live block",
   .assumed "libc reference behaviour; not proved in this repository"⟩

def free : Contract :=
  ⟨"free",
   "releases a live block; double free or freeing a non-live block is undefined",
   .assumed "libc reference behaviour; not proved in this repository"⟩

def boundsCheck : Contract :=
  ⟨"bounds_check",
   "pure predicate: index in [0, len) implies no out-of-bounds access (EnvSpec.Models.boundsCheck_sound)",
   .verified⟩

def calloc : Contract :=
  ⟨"calloc",
   "returns NULL or a fresh zero-initialised block of `n * size` bytes",
   .assumed "libc reference behaviour; not proved in this repository"⟩

def realloc : Contract :=
  ⟨"realloc",
   "returns NULL leaving `p` live, or a fresh block of `n` bytes and frees `p`",
   .assumed "libc reference behaviour; not proved in this repository"⟩

def lib : Library :=
  ⟨"posix", [malloc, free, boundsCheck, calloc, realloc]⟩

/-- Inferred bounds helper for an unannotated wrapper; flagged assumed. -/
def inferredWrapper (name : String) : Contract :=
  Contract.inferred name "wrapper preserves caller bounds precondition" "wrapper signature"

end Posix
end EnvSpec
