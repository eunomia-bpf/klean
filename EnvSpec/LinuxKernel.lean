import EnvSpec.Provenance
/-!
Linux kernel external-symbol contracts relevant to the BPF runtime showcase:
`kmalloc`/`kfree`, `refcount_t`, `spin_lock`, `rcu_read_lock`, `copy_from_user`,
and the `bpf_map_ops` table.

Contracts marked `verified` have companion proofs in this repository (see
`Klean/ContractModels.lean`); the rest are explicit assumptions.
-/
namespace EnvSpec
namespace LinuxKernel

def kmalloc : Contract :=
  ⟨"kmalloc",
   "returns NULL or a fresh block of at least `size` writable bytes, uninitialised",
   .assumed "kernel allocator reference semantics"⟩

def kfree : Contract :=
  ⟨"kfree",
   "releases a live allocation; double free is undefined",
   .assumed "kernel allocator reference semantics"⟩

def refcount_t : Contract :=
  ⟨"refcount_t",
   "saturating atomic counter: inc is monotone, dec to zero emits release fence",
   .verified⟩

def spin_lock : Contract :=
  ⟨"spin_lock",
   "mutual exclusion: at most one holder; unlock restores the lock state",
   .verified⟩

def rcu_read_lock : Contract :=
  ⟨"rcu_read_lock",
   "nested read-side critical section; `rcu_read_unlock` pairs with it",
   .verified⟩

def copy_from_user : Contract :=
  ⟨"copy_from_user",
   "copies `n` bytes from user memory; returns bytes not copied (0 on success)",
   .assumed "user-memory faults are modelled as a partial copy"⟩

def bpf_map_ops : Contract :=
  ⟨"bpf_map_ops",
   "operations table: every map type provides a consistent map_alloc/map_free pair",
   .assumed "operations-table convention"⟩

def lib : Library :=
  ⟨"linux-kernel",
   [kmalloc, kfree, refcount_t, spin_lock, rcu_read_lock, copy_from_user, bpf_map_ops]⟩

/-- Inferred bounds helper for a map lookup wrapper; flagged assumed. -/
def inferredLookup (name : String) : Contract :=
  Contract.inferred name "returns a live value while the map lock is held" "call-site shape"

end LinuxKernel
end EnvSpec
