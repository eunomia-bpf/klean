# Linux 7.4+ Declarative Verification Use Case

This directory is a **purely declarative consumer** of `klean`'s generic [`extractor/`](../../extractor/) (`klean-extract`) and [`solver/`](../../solver/) (`klean-solve`) engines. Per [DECISIONS.md](../../DECISIONS.md), **zero `.lean` files** are permitted under `usecases/`.

## Layout
- `linux-pin.json` & `configs/*.fragment`: pinned mainline Linux 7.4.0+ commit (`f69035c81`) and 7 Kconfig profile fragments (`minimal-boot`, `up`, `smp`, `preempt-rt`, `bpf-seccomp-net`, `no-bpf`, `fs-mm-debug`).
- `klean.toml`: top-level declarative verification configuration.
- `module/`: real out-of-tree `.ko` fixture (`snapshot.c`, `Kbuild`, `snapshot.toml`).
- `cross_config/`: declarative lock/IDR C fixtures and `.toml` rules (`locks.c`, `locks.toml`, `idr.toml`, `profiles.py`).
- `scripts/`: `fetch-and-verify.sh`, `verify.py`, `compare.py` invoking `extractor/llvm/extract.py` and `solver/flow/solve.py`.
- `ci/`: `action.yml`, `pillars.c`, `pillars.toml`, `smoke.py`.
- `SUBSYSTEM_REPORT.md`: honest automatic solver baseline (**198 / 301** graphs certified with zero hand-written proofs; remaining 103 tracked as generic solver gaps).

## Running Declarative Smoke Tests

```bash
python3 usecases/linux/ci/smoke.py
python3 usecases/linux/scripts/compare.py
```

The smoke suite now invokes `klean-extract llvm` on ephemeral compilation
databases, replays resource certificates in Lean, and exercises `klean-solve
equiv` with `module/livepatch.toml`. It needs the built extraction and solving
executables. `--lean` additionally requires Lean to reject five altered
resource certificates, including a missing callback drain.

`cross_config/flow.toml` checks the ordinary-lock sleep distinction across all
eight combinations of `CONFIG_PREEMPT_RT`, `CONFIG_SMP` and `CONFIG_BPF` in
`ci/safety.c`: sleep under the ordinary lock fails on non-RT and passes under
its RT contract. Each combination's compiled integer observation distinguishes
its selectors; four accepted resource certificates are replayed in Lean. This
is a fast preprocessor/contract regression fixture, not verification of eight
resolved Linux builds. The pinned kernel profiles remain a separate workflow.
