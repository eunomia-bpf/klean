# `usecases/` — Declarative Verification Targets

Directories under `usecases/` are **purely declarative consumers** of Leancc's
domain-agnostic [`extractor/`](../extractor/) and [`solver/`](../solver/)
engines.

Per [`DECISIONS.md`](../DECISIONS.md) (enforced by `scripts/check_generic_only.py`):
- **Zero `.lean` files** are permitted under `usecases/`.
- All target configurations are declarative (`.toml` packs, Kconfig profiles,
  pinned source metadata, and driver scripts invoking `klean-extract` and
  `klean-solve`).

## Available Use Cases

- [`usecases/linux/`](linux/README.md): Whole-kernel verification of unmodified
  mainline Linux 7.4+ (`vmlinux` / minimal bootable & multi-Kconfig builds,
  inline assembly, linked ELF boot entry, and out-of-tree `.ko` modules).
