# Proof-carrying procfs module

`snapshot.c` is an external Linux module with a procfs ioctl, a reserved
character device number, a one-shot timer and a reboot notifier. The same
C source goes through Kbuild for code and LLVM IR. The proofs and artifact
digest stay outside the object. No runtime checks or loader changes are
required.

## Replay

Run from the repository root with Lean 4.35, Python 3.11 or newer, GNU Make
and the LLVM installation used for the kernel on `PATH`. Set `BUILD` to the
existing x86-64 Kbuild output directory with its `source` link, compilation
database and `System.map`. The module IR needs debug types for the procfs
layout check (`CONFIG_DEBUG_INFO=y` here). Use a fresh output directory.
Run the Python command directly so Lake's bundled Clang does not override
the kernel compiler.

```sh
lake build
out="$(mktemp -d)/snapshot"
python3 usecases/linux/module/replay.py "$BUILD" "$out"
(cd "$out" && sha256sum -c verified.sha256)
```

To check the standalone statements without a kernel tree, compile
the imports in dependency order. `Inode`, `Timer`, `Spin`, `Hook` and `Device` use
`Entry`. `Major` imports `Device`.
These files are outside the default Lake library targets.

```sh
out="$(mktemp -d)"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
cd usecases/linux/module
lean -o "$out/Snapshot.olean" Snapshot.lean
lean Buffer.lean
lean -o "$out/Rundown.olean" Rundown.lean
lean -o "$out/Entry.olean" Entry.lean
lean -o "$out/Reclaim.olean" Reclaim.lean
lean Inode.lean
lean Timer.lean
lean Spin.lean
lean Hook.lean
lean -o "$out/Device.olean" Device.lean
lean Major.lean
```

The tested kernel was Linux 7.4.0+ at
`f69035c81d74357401522b7e4275fa6d7f482a85` with Clang 19.1.7.
**This build has CONFIG_MODULES disabled.** Kbuild produced a real
`-DMODULE` object with `init_module` and `cleanup_module`. The replay checked
all 18 undefined symbols against export declarations and `System.map`.
The empty export table cannot establish loadability. No link, insertion or
removal was tested on this build.

For a compatible build with `CONFIG_MODULES=y` and `CONFIG_MODULE_UNLOAD=y`,
the script also requires the imports in the vmlinux rows of `Module.symvers`,
runs Kbuild's `modules` target and records the digest of `snapshot.ko`.
This branch remains untested. Changes in configuration or compiler may
require reviewing the IR and updating the contracts in `snapshot.toml`.

## What the certificate checks

- **Ownership.** Replay follows both polarities of each acquisition test
  and resolves the return phis. Four init failures and the success path
  followed by unload must balance. Releases match the acquired storage
  and unwind in reverse order. At each `kfree`, only the allocation can
  still be live. The timer and notifier are registered before procfs.
- **Character device reservation.** Replay checks the two exported
  wrappers and both internal helpers in `fs/char_dev.c`. The 26-block
  registration graph includes both countdowns in the dynamic major search.
  `Device.lean` proves the selected major is at most 511. Allocation failure
  returns an error without locking. Exhaustion and overlap unlock and free
  the temporary record. In each case the pointer error truncates to a
  nonzero i32. Only publication saves a device number. Both insertion
  branches initialize the key and save the successor before publication.
  Reversing the cleanup test skips the free on the exhaustion path.
- **Dynamic major search.** `Major.lean` computes a walk of the registration
  graph from the bucket contents under the mutex. Majors 254 through 234
  need an empty bucket. Majors 511 through 384 need only the absence of that
  major in the chain at index `major % 255`. For every table the walk
  selects the first available candidate or follows the exhaustion path.
  The proof checks both signed decrements for overflow, the transition
  between ranges and all 149 retry decisions. With correct hashing the
  chosen major is absent from the entire table. Its insertion skips smaller
  majors and stops at a larger one or the end, so it never enters the
  equal-major overlap checks. A test places 511 behind 256 and inserts
  510 after 255. Reversing the equality branch in the chain traversal
  accepts an occupied major.
- **Character device release.** Replay follows the saved device number
  from `alloc_chrdev_region` to both calls of `unregister_chrdev_region`.
  For a major at most 511 and a single minor starting at zero, `Device.lean`
  proves the unsigned range loop runs once and recovers all three fields.
  It checks the bucket search for any number of preceding entries with
  different keys. The matching node is spliced under the mutex and passed
  to `kfree` after unlock. If the published bucket stays unchanged until
  release, the proof derives the insertion position and recovers the
  original bucket in order, including after hash collisions. Each path
  that acquired the number releases it once between timer shutdown and
  label release.
- **Atomic context.** Both ioctl paths, the timer and the notifier are
  checked with `Klean.Flow`. Replay matches the saved IRQ flags, the lock
  operand and the x86 preemption count operations for this RCU read
  section. It expands `settle` at its call site and checks the edge from
  exported `msleep` to `schedule_timeout` in the kernel. The optional
  preemption thunk after RCU unlock also counts as a potential sleep.
- **Exported IRQ helpers.** Replay checks the saved flags, compare-exchange
  and slow path of `_raw_spin_lock_irqsave` in `kernel/locking/spinlock.c`.
  In `_raw_spin_unlock_irqrestore`, the unlock store precedes the test of
  bit 9 of the saved flags. Only a set bit leads to `sti`. The decrement
  of the per-CPU preemption counter can separately trigger the preemption
  thunk. `Spin.lean` proves that a positive outer count excludes that
  branch, even if the high reschedule bit changes during the critical
  section. A zero outer count can reach the thunk after unlock. Reversing
  the zero test permits the thunk with a live outer count.
- **Timer expiry.** Replay checks the timer layout against debug fields in
  both translation units. It follows the callback from `timer_init_key`
  through the function slot to the indirect call in `call_timer_fn`.
  Flow checks the base lock on all 33 blocks of `run_timer_softirq`.
  Both callback paths mark the running timer and unlink it before dropping
  the lock. The lock is taken again before clearing the running pointer.
  A null function skips the callback.
- **Timer shutdown.** `Timer.lean` checks the lock handoff across retries
  in `lock_timer_base`. When the same timer is running, the attempt returns
  −1 without detaching it. Both signed tests in `__timer_delete_sync`
  retry that result. Otherwise, `detach_if_pending` returns zero for an
  idle timer or unlinks the pending timer, clears its back link and returns
  one. Shutdown clears the function slot before restoring the IRQ flags.
  Each compiled path that arms the timer calls shutdown once before
  releasing the device number and label. Every return leaves the timer
  unqueued, with no running callback and a null function. Witnesses cover
  cancellation and two busy retries. Reversing only the second sign test
  permits a return during the callback.
- **Reboot notification.** Replay checks that the registration, restart,
  shutdown and removal calls use the same blocking notifier chain. For
  a fresh hook after boot, registration saves the successor before publishing
  the node under the write semaphore. `Hook.lean` follows the unregistration
  loop for any number of preceding nodes, including a head match. It
  checks the splice before the write unlock. Both procfs creation failure
  and normal unload unregister the hook exactly once before timer shutdown.
- **Callbacks racing removal.** A notifier may observe a nonempty chain
  before taking the read semaphore. The traversal starts from a second
  load under the lock. Flow checks the read hold at every indirect call,
  including loop iterations. A writer excludes all readers. Once the
  unique hook is unlinked, no call to it remains active, even if a
  delayed reader enters later. Removing the locked reload from the
  protocol permits a stale call after removal.
- **User copy.** Linux delegates the copy to `proc_reg_unlocked_ioctl`
  in `fs/proc/inode.c`. For command `0x80087301` the table specifies no
  input and eight output bytes. Replay traces the two i32 writes back
  to the initialized label and counter. Lean checks the encoded direction
  and size, every write against the allocation and every output byte
  against the writes. A separate 29-block, 51-edge Flow certificate proves
  pin balance on all finite exit walks and absence of a pin on every walk
  reaching either user copy, including retries.
- **Buffer lifetime and return value.** Replay checks the module's
  `proc_ops` and `proc_ioctl_arg` offsets against its LLVM debug types.
  In the dispatcher it follows the descriptor loads through the size
  phis, unsigned maximum and zero extension to the allocator. It checks
  the buffer phi, indirect call target, argument selection, signed guards,
  user pointer, copy length, cleanup pointer and both return phis.
  `Buffer.lean` uses the ten extracted branch polarities and the singleton
  table to rule out a second descriptor and an inbound copy. The command's
  14-bit size fits the signed guard. Every outbound copy follows a command
  match, successful allocation and nonnegative callback result. Every
  returning path frees a successful allocation exactly once, including
  failure of the second pin. A nonzero copy residue returns `-EFAULT`.
  Concrete walks cover both copy outcomes and show how reversing the
  residue test would hide a short copy.
- **Procfs registration.** Replay follows `proc_create` through the
  regular-file check, allocation, initialization of the empty child tree
  and store of `snapshot_ops`. It checks all 17 operation slots, the flag
  phis on the selected path, and the node and link operands of insertion.
  `Entry.lean` checks the 60-block `proc_register` graph for both values
  of the inherited force-lookup bit. The tree search can take arbitrarily
  many steps. Failure to allocate an inode number frees the entry.
  A duplicate unlocks, releases the number and frees the entry. Only
  insertion followed by unlock returns the entry. Its flags enable the
  dispatcher and leave the permanent bit clear.
- **Directory search.** Replay follows the eight-byte name through the
  length store in `__proc_create`, the inlined insertion loop in
  `proc_register` and the nine blocks of `pde_subdir_find`. It checks
  the embedded node, name and length offsets against debug fields. Both
  loops compare unsigned lengths first. Only equal lengths reach
  `memcmp`. Insertion tests zero before the sign, while lookup tests the
  sign first. The child phis select offset 16 for left and 8 for right.
  On a hit the reader subtracts 120 from the node to recover the entry.
- **Name and entry identity.** `ProcTree` in `Inode.lean` checks both
  branch orders and proves lookup returns a pointer exactly when the
  ordered tree contains that name and pointer. Registration rejects a
  duplicate. Before rebalancing, a successful link preserves the order
  and all existing bindings and adds exactly the new one. After
  rebalancing, the same entry is found wherever it moved, provided the
  tree remains ordered and retains the binding. `held_over_unload` uses
  this lookup result for the reference increment. Reversing the equality
  test can return a different eight-byte name.
- **Lookup and inode ownership.** In the 12-block `proc_lookup_de` graph,
  a miss unlocks with no reference change. A hit increments the entry's
  reference count under the read lock and unlocks before calling
  `proc_get_inode`. For a positive count with room for one more reference,
  `Inode.lean` proves the 32-bit increment and the signed test of
  `(old + 1) | old` bypass both warnings. In the 19-block inode constructor,
  allocation failure drops that reference. Success saves the same entry,
  copies the regular mode and selects `proc_reg_file_ops`. All three
  splice paths pass the returned inode to the VFS.
- **Dispatch and destruction.** Replay checks the allocation and free hooks
  in `proc_sops` and the ioctl slot in `proc_reg_file_ops` against debug
  member names and offsets. The embedded inode begins 72 bytes into the
  allocation. The saved pointer at inode offset −48 is initially cleared,
  then written by the constructor and read by both the ioctl dispatcher
  and `proc_free_inode`. The five-block destructor drops the reference
  before freeing the inode container. Reversing the pointer test skips
  this put. For a completed lookup lifetime, allocation failure and
  destruction together account for exactly one put per hit.
- **Leaf teardown.** Replay follows the saved pointer into `proc_remove`,
  the write lock and the 19-block `__remove_proc_subtree` graph. It checks
  the empty-node test, parent tree, first loop phi and child test. For a
  still-linked leaf, every returning walk erases the node, drops the lock,
  calls `proc_entry_rundown` on that very entry and then calls `pde_put`.
  The combined theorem applies the counter result only when the trace
  actually calls rundown. Swapping the empty-node successors allows a
  return with just an unlock and one outstanding pin.
- **Procfs removal.** For a removable entry, replay follows both inlined
  pin loops, including each failed compare-exchange's old value, through
  the signed retry guard. It checks the matching `pde_unpin` decrement
  and wake condition. In `proc_entry_rundown` it extracts the 13 blocks,
  21 edges, bias addition and three wait tests. The equality edges are
  recorded separately because sorting the graph loses branch polarity.
  Lean proves that once removal adds the bias, even a caller that read
  the old count earlier cannot acquire a new pin. Only the last unpin
  during removal selects the wake path. Every return has zero outstanding
  pins. A concrete proof follows a contended wait to completion. Reversing
  just the first wait test gives a return with one outstanding pin.
  Each update uses 32-bit addition. The invariant proves that the signed
  result stays in range. In the inspected x86-64 `vmlinux`, the three
  wait branches use `jo` or `jno` after comparing zero against the loaded
  word. Lean proves that signed overflow in this subtraction is equivalent
  to a drained counter. The instruction mapping was checked manually.
- **Entry reclamation.** Zero callback pins can coexist with live inode
  references. Replay checks the separate reference count at offset 4,
  initialized to one, and both five-block graphs in `pde_put` and `pde_free`.
  `Reclaim.lean` proves that the locked decrement frees the inode number
  and entry exactly once when the old count is one. With more references,
  it frees neither. A nonpositive old count selects the warning path.
  A checked example keeps a second reference across removal and drops it
  later. The combined `held_over_unload` theorem starts with the tree's
  single reference, follows a successful lookup, then checks removal and
  inode destruction with no intervening reference updates. At unload,
  no pins remain and the entry stays allocated. The inode's final put
  reclaims the entry. Reversing the last-reference test frees it at count two.
- **Storage and inode number.** Replay follows the slash-free name through
  `__xlate_proc_name` and the nine-byte copy into the entry. The regular
  file skips both the symlink-data free and the separate name free.
  Registration skips the auxiliary allocations for `open` and `seq_direct`.
  On registration failure or final release, `pde_free` passes those fields
  to `kfree` and returns the entry to its original cache. For every ID from
  0 through 0x0fffffff, Lean proves the signed addition stays in range,
  the unsigned inode number is 0xf0000000 plus the ID, and both duplicate
  cleanup and final release recover that ID with 32-bit addition.
- **Negative builds.** `TEST_LEAK` skips the final free. `TEST_SLEEP` moves
  the helper under the IRQ-saving spinlock inside RCU. Lean proves each
  compiled projection matches its intended fault and fails acceptance.
  Both builds are overwritten by the good case. A compilation or extraction
  failure fails the run.

## Trust boundary

`Replay.lean` records the projected evidence and names each module build
theorem with the SHA-256 of its artifact. AxiomGate checks 131 standalone
statements and 44 fresh projection theorems. Replay also audits every
declaration in the eleven imported proof files. Only after replay and a final
digest comparison does the script write `verified.sha256`. Keep the digest
with a trusted build record. The digest identifies the checked bytes. It
does not authenticate their origin.

The proofs concern this fixture's extracted traces and the reviewed kernel graphs.
Kbuild, the compiler, the extractor, the projection and the link between IR
and machine code remain trusted. The script compares the two compilation
commands and checks reviewed kernel function bodies for drift. The dispatcher
proof assumes the same registered operations and descriptor for the two
successful pins, with stable contents during each pin. A successful
allocation supplies a valid, non-error pointer
to the requested extent until freed. The copy primitive respects the
supplied length and reports uncopied bytes. A short copy may already have
transferred a prefix. The proof covers the entire requested range.

The counter proof covers finite interleavings on one initially unused,
nonpermanent entry with one removal, fewer than 2³¹ simultaneous pins and
one release per held pin. It assumes linearizable x86 atomic operations
and coherent counter loads. The ghost count represents outstanding pins,
including other users of the same protocol. The proof does not establish
eventual progress or the scheduler's wakeup behavior.

The entry proof assumes zeroed fresh storage, valid inode allocation,
the kernel tree and locking contracts, and stable mode, flags and operations
after publication. No other caller removes the leaf or inserts children.
The directory proof assumes a lookup of the same eight bytes in the same
parent, valid byte lengths and the standard unsigned byte comparison
contract for `memcmp`. It assumes the tree under the read lock is ordered
and that rebalancing and intervening updates preserve the new binding.
It does not verify the rotations or the lock implementation.
The VFS supplies a fresh inode on successful allocation, preserves its
saved pointer, associates the file with that inode
and calls the destructor once at the end of its lifetime. The proof covers
all three splice branches without relying on a particular splice result.
It does not establish eventual destruction. The reference history assumes
linearizable updates, a live reference for each get, one put per
owned reference and fewer than 2³¹ references. String operations, allocator
semantics and the behavior of other reference holders remain contracts.
The result does not require all inode references to disappear at unload.

The device proof assumes a fresh non-error allocation on success,
well-formed lists under the mutex and a stable device number. The search
uses one locked snapshot. Table-wide freshness at selection assumes that
each record is in its hash bucket. `device_roundtrip` uses the published
bucket at removal and needs no separate premise about earlier matches.
If that bucket changes between calls, `device_release` still applies
provided the record remains linked with no earlier match for its key.
The proof does not address concurrent changes outside the locking protocol
or general minor-range allocation. The module reserves a number only.
It does not install file operations on a character device.

The timer proof covers finite interleavings for one initialized timer with
no rearming or replacement of the function. Timer wheel selection, correct
base ownership across migration, well-formed lists, serialized critical
sections and synchronous invocation of the selected callback are contracts.
The proof does not establish eventual return. The IRQ proof assumes the
x86 instruction effects, a nonblocking queued lock slow path, and a stable
outer preemption count with room for the increment below 2⁶³. A nonzero
outer count applies in timer softirq context and inside the ioctl's RCU
section. It is not required of the reboot notifier.

The notifier proof assumes execution after `SYSTEM_BOOTING`, when both
writers use the semaphore. It assumes a fresh unique hook, a well-formed
chain, a stable callback and no independent removal or re-registration.
Other hooks may change the position of this hook. The proof relies on
read/write exclusion, synchronous calls and coherent list traversal from
the locked reload. It does not cover the lockless boot path. Arbitrary
indirect calls, user address validity and the full kernel remain outside
this proof.
