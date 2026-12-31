# Linux 7.4 subsystem resource sweep

The 2026-12-31 sweep uses the unchanged Linux `7.4.0+` revision
`f69035c81d74357401522b7e4275fa6d7f482a85` and the existing `build-minimal`.
The declarative [scope manifest](packs/sweep.toml) partitions every compiled C
unit. The [resource pack](packs/resources.toml) supplies effects through the
generic extractor/solver interfaces; no target Lean file or call allowlist
is used. See the [scoreboard](../../docs/whole-kernel-scoreboard.md) for hashes,
timings, trust boundaries and reproduction commands.

## Current measured population

| Scope | C TUs | Functions | Active Flow | Lean checked | Open local diagnostics |
| --- | ---: | ---: | ---: | ---: | ---: |
| mm | 58 | 1680 | 306 | 168 | 138 |
| fs | 95 | 2224 | 500 | 337 | 163 |
| ipc | 0 | 0 | 0 | 0 | 0 |
| locking | 9 | 138 | 40 | 30 | 10 |
| sched | 4 | 672 | 150 | 97 | 53 |
| drivers | 88 | 2386 | 518 | 468 | 50 |
| net | 0 | 0 | 0 | 0 | 0 |
| crypto | 0 | 0 | 0 | 0 | 0 |
| bpf | 60 | 2544 | 125 | 116 | 9 |
| other | 459 | 7335 | 812 | 644 | 168 |
| **Total** | **773** | **16979** | **2451** | **1860** | **591** |

`ipc`, `net` and `crypto` have no compiled C inputs in this configuration.
Their zero rows are absence of coverage, not successful verification. The
build/configuration is not changed to populate them. `other` includes the
remaining architecture, kernel, library and generated C inputs. Inactive
functions have no resource rule selected and are excluded from acceptance.
All 1860 candidates passed Lean/AxiomGate replay. Raw verdicts and call
resolution are retained for every function in `graph.jsonl`.

## Triage and generic correction

- `arch/x86/mm/init_64.c:sync_global_pgds` contains nested acquisitions of the
  same resource kind, for `pgd_lock` and an inner page-table lock. The original
  release erased both records and produced `state-conflict`. Releasing one
  occurrence preserves the outer lock and the real function now has a
  Lean-checked local certificate. The generic theorem
  `Klean.Flow.balanceStepK_release_sound` proves that a successful release
  consumes exactly one record. Both native invariant producers use the same
  transition. Existing all-walk soundness theorems are rechecked.
- `fs/fs-writeback.c:wb_writeback` is the one previously accepted function
  now reported as `state-conflict`. It acquires `inode->i_lock`, releases
  `wb->list_lock`, then calls `inode_sleep_on_writeback`, which drops the inode
  lock. The pack has no summary for that helper. Bulk removal previously
  erased both locks at the explicit unlock and hid this missing effect.
  The diagnostic remains open for inferred helper-summary support; it is not
  a confirmed Linux defect. Overall, 92 functions gain a certificate and one
  loses its previous candidate status.
- The nested-resource regression also rejects an outer leak after an inner
  release; the initial implementation accepted that projected trace. A
  blocking guard remains active while the outer resource is held. These are
  solver corrections, not Linux source defects.
- `drivers/char/misc.c:misc_seq_start` / `misc_seq_stop` transfer `misc_mtx`
  across `seq_operations` callbacks. Empty default boundaries report
  `exit-conflict` / `release-unheld`. The separate
  [iterator pack](packs/misc-iterator.toml) replays explicit exit/entry
  interfaces; both pass. Callback pairing is still an external assumption,
  and these certificates do not increase the main sweep's count.
- `arch/x86/mm/pat/set_memory.c:set_memory_enc_stop_conversion` deliberately
  retains its write lock and has a conditional `down_write_trylock` path.
  Its exit diagnostic is not evidence of an upstream leak. A result-dependent
  boundary and branch-sensitive acquisition remain open generic work.
- `arch/x86/mm/fault.c:do_user_addr_fault` reaches `mmap_read_unlock` after
  `lock_mm_and_find_vma`. A helper-derived acquisition summary is absent from
  this pack. Its release diagnostic requires interprocedural reasoning before
  any source-bug conclusion.

The sweep still has open local diagnostics: **429**
`release-unheld`, **98** `state-conflict`,
**64** `exit-conflict`, and
**0** `forbidden-held`.
Path-sensitive conditional effects, inferred helper summaries, object-level
resource identity and callback composition remain generic solver gaps.
There is no confirmed upstream defect from this pass, so no Linux patch is
added. See the [patch index](../../patches/README.md).

## Historical baseline

The earlier six-scope report covered 41 C units, 1,357 functions and 301
selected Flow graphs, with 198 certificates. Its legacy implicit interfaces
and rules differ from the explicit empty-boundary whole-build pack above;
these counts are not a like-for-like coverage comparison. The current
before/after comparison uses the same complete population and pack and is
recorded in the scoreboard.
