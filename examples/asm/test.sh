#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."

# Stream one translation unit at a time. No generated Lean or stored IR.
python3 -B - <<'PY' | lake env lean --run examples/asm/Check.lean
import json
import subprocess

import sys; sys.path.insert(0, "extractor/llvm"); from extract import asm_sites, iter_functions

source = "examples/asm/ops.c"
for arch in ("x86_64", "aarch64"):
    ir = subprocess.check_output([
        "clang", "-target", arch + "-unknown-linux-gnu", "-O2",
        "-S", "-emit-llvm", source, "-o", "-"
    ], text=True)
    for fn in iter_functions(ir):
        for site in asm_sites(fn):
            print(json.dumps(dict(source=source, function=fn["name"], site=site)))
PY
