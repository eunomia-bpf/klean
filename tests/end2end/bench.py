#!/usr/bin/env python3
"""Measure kernel replay of cyclic closure and sparse TCB certificates.

After lake build, run under the shared build lock:
  python3 tests/end2end/bench.py 4096 8192 16384
These are synthetic certificate measurements, not semantic coverage results.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]


def source(size):
    return f'''import Solver.EndToEnd
import Solver.AxiomGate
open Solver.EndToEnd
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def nodes : List Node := (List.range {size}).map fun i =>
  Node.mk true #[.function ((i + 1) % {size})]
def oldLedger : List (Option Leaf) := List.replicate {size}
  (some (Leaf.mk .hardware "device-state" "v1"))
def newLedger : List (Option Leaf) := (List.range {size}).map fun i =>
  if i % 2 == 0 then oldLedger.head! else none
theorem closed : checkClosure nodes.toArray
    (Certificate.mk (Array.replicate {size} true) #[]) = true := by
  apply checkFullClosure_sound
  decide +kernel
theorem shrinking : checkMonotonic oldLedger.toArray newLedger.toArray = true := by
  apply checkLedgerScan_sound
  decide +kernel
open Lean in
run_cmd do
  let env <- getEnv
  for n in [``closed, ``shrinking] do
    unless Klean.constantOk env n do throwError "AxiomGate rejected {{n}}"
'''


def main():
    sizes = list(map(int, sys.argv[1:])) or [4096, 8192, 16384]
    if any(n < 1 for n in sizes):
        raise ValueError("sizes must be positive")
    with tempfile.TemporaryDirectory() as tmp:
        for size in sizes:
            path = Path(tmp) / "Replay.lean"
            path.write_text(source(size))
            start = time.perf_counter()
            subprocess.run(["lake", "env", "lean", "-j2", "-M6656", path], cwd=ROOT, check=True)
            print(json.dumps(dict(nodes=size, ledger_slots=size, seconds=time.perf_counter() - start)), flush=True)


if __name__ == "__main__":
    main()
