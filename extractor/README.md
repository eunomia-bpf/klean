# `extractor/` — Generic C / LLVM IR / Assembly Extractor

Command: **`klean-extract`** (or **`klean extract`**).

This top-level component handles all front-end ingestion of unmodified C projects, `compile_commands.json` databases, Clang LLVM IR, and inline assembly sites. Per [DECISIONS.md](../DECISIONS.md):

- **Owns**:
  - `extractor/Extractor/` — Lean `Extractor` library and `klean-extract` CLI (`CompileCommands`, `Extract`, `Inspect`, `Context`, `Contracts`, `Flow`, `CLI`).
  - `extractor/llvm/extract.py` — Streaming Clang LLVM IR -> typed CFG / SSA / DWARF GEP / inline-assembly site extractor.
  - `extractor/llvm/verify_bridge.py` — Bridge feeding freshly extracted IR into declarative Flow packs.
- **Does NOT own**: proof tactics, abstract interpretation, Flow certificate solving, ISA discharge, or target-specific models (those belong in [`solver/`](../solver/)).

## CLI Usage

```bash
lake build klean-extract
.lake/build/bin/klean-extract --help
.lake/build/bin/klean-extract csyntax <file.c> <Mod> [--ns NS] [--out-dir DIR]
.lake/build/bin/klean-extract llvm --build-dir <dir> --work-dir <out>
```
