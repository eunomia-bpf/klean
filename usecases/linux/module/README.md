# Linux Kernel Module Target (`snapshot.c`)

This directory contains a real out-of-tree Linux kernel module C fixture (`snapshot.c`, `Kbuild`) and declarative verification rules (`snapshot.toml`).

Per [DECISIONS.md](../../../DECISIONS.md), hand-written per-module Lean state machines are prohibited. All module verification runs strictly through the generic `extractor/` (`klean-extract`) and `solver/` (`klean-solve`) pipeline over Clang-extracted LLVM IR and declarative rule packs.

The fast contract regression suite uses `safety.toml` with the unlinked
`../ci/safety.c` fixture. It checks raw-lock, RCU and reference balance, forbids
sleep while raw/RCU resources are held, and enforces detach-before-drain-before-
free with explicit teardown entry/exit resources. External primitive contracts
are assumptions. These are resource-kind checks, not pointer-identity checks
or an arbitrary-concurrency proof of teardown UAF freedom. They do not yet
certify the complete `snapshot.c` module.

`livepatch.toml` selects the locked old/replacement functions in that fixture.
`klean-solve equiv old.ll new.ll --pack usecases/linux/module/livepatch.toml`
replays structural return-or-trap equivalence and both Flow boundary contracts.
An arithmetic-result mutation and a lost unlock must fail. Identical traps
satisfy this relational property; it does not claim absolute UB freedom.
