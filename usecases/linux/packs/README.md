# Linux resource projections

`sweep.toml` partitions the existing compilation database into nine requested
subsystems plus `other`. It never selects a smaller compilation set. A scope
with no compiled C units is reported as zero; enablement in the source tree
alone does not establish coverage.

`resources.toml` supplies unconditional lock, mutex, read/write semaphore and
RCU effects, plus explicit blocking-call guards. It replaces the solver's
legacy default rules. There is no call allowlist. Unlisted calls, indirect
calls, inline lock implementations and conditional acquisitions have no
inferred resource effects. The assembly-global binding classifies the existing
counter sites for ISA replay; it supplies no Flow acquisition/release rule.

The generic checker requires empty entry/exit resources unless a function has
an explicit boundary contract. Certificates establish the projected local CFG
property under the selected rules. They do not establish callee correctness,
object identity, callback pairing, memory safety or whole-kernel
compositional closure. The graph retains direct, external, ambiguous and
indirect calls so these obligations remain visible.

`misc-iterator.toml` provides explicit local interfaces for the paired
`misc_seq_start` and `misc_seq_stop` callbacks in `drivers/char/misc.c`.
The former acquires `misc_mtx` even when the iterator result is null; the latter
unconditionally releases it. Their registration in `misc_seq_ops` supports
this interface choice. The caller's start/stop pairing remains an assumption,
not a theorem supplied by these two local certificates. This focused replay
does not increase the empty-boundary sweep's accepted count.

Run from the repository root after building the public commands:

```sh
SOURCE=/path/to/linux
BUILD=/path/to/build-minimal
WORK=/tmp/klean-whole-sweep
LOCK=/path/to/shared/build.lock
python3 usecases/linux/scripts/sweep.py --source-dir "$SOURCE" \
  --build-dir "$BUILD" --work-dir "$WORK" --lock "$LOCK"
```

`WORK` must not exist and must be outside the source, build and repository.
Extraction invokes Clang sequentially and strips dependency-file outputs;
it does not rebuild or write the kernel tree. Flow and ISA replay use the
shared lock. `summary.json` contains input digests, scope totals and elapsed
wall time; `graph.jsonl` retains each local verdict and call-resolution record.
The two Flow logs distinguish cold checks from successful cached receipts.
`asm-index.jsonl` retains individual residual trust entries. Generated IR,
SQLite caches and proof sources stay outside the repository.

To replay the iterator interfaces against the same unmodified module:

```sh
mkdir "$WORK/iterator-ir"
python3 - "$BUILD" "$WORK" <<'PY'
import json, pathlib, sys
sys.path.insert(0, 'extractor/llvm')
import extract
build, work = map(pathlib.Path, sys.argv[1:])
for entry in json.loads((build / 'compile_commands.json').read_text()):
    if entry['file'].endswith('/drivers/char/misc.c'):
        (work / 'iterator-ir/misc.ll').symlink_to(extract.ll_path(work / 'ir', entry))
PY
flock "$LOCK" .lake/build/bin/klean-solve cache \
  --work-dir "$WORK/iterator-ir" --cache "$WORK/iterator.sqlite" \
  --pack usecases/linux/packs/misc-iterator.toml \
  --graph-jsonl "$WORK/iterator.jsonl" --jobs 2
```

Inspect `misc_seq_start` and `misc_seq_stop` in both graphs: the sweep reports
`exit-conflict` and `release-unheld`; the interface replay reports `candidate`
for both and records Lean-checked receipts. No upstream patch is indicated by
these two diagnostics.

## Scalar port traces

Run `klean-solve linked "$BUILD/vmlinux" --work-dir "$WORK/ports"` with a
fresh directory. The `ports.trace` entry in `summary.json` counts addresses
in one joint proof over the ELF literal. Each row in `port-trace.jsonl`
identifies a member of `checkedPorts` in `PortTrace.lean`. These addresses
overlap the single-instruction receipts.

The contract projects accepted requests on one register bank. It covers
maskable interrupts, ordinary decoded instructions with local ISA data,
and memory steps preserving the port instruction bytes at link addresses.
Posted writes count at issue. The contract does not establish reachability,
page-table setup, queue drainage, or external device behavior.

`serial-ready.toml` supplies a ready-state fixture for
`tests/boot/port_trace.lean`. The test supplies register inputs to a status
read and a byte output for each payload byte. It checks the accepted bytes
and rejects blocked readbacks. The fixture does not establish a calling
path from a system call or behavior of a physical serial device.
