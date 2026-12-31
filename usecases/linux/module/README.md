# Linux Kernel Module Target (`snapshot.c`)

This directory contains a real out-of-tree Linux kernel module C fixture (`snapshot.c`, `Kbuild`) and declarative verification rules (`snapshot.toml`).

Per [DECISIONS.md](../../../DECISIONS.md), hand-written per-module Lean state machines are prohibited. All module verification runs strictly through the generic `extractor/` (`klean-extract`) and `solver/` (`klean-solve`) pipeline over Clang-extracted LLVM IR and declarative rule packs.
