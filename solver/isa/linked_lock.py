"""Replay locked x86-64 updates against an ELF64 file."""

import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]

# Only decimal address/size pairs enter Lean source. The disassembly only proposes spans.
REPLAY = r"""
import Solver.Machine.Memory.LockedTrace
import Solver.AxiomGate

open Lean Solver.Machine Solver.Machine.Memory.Linked Solver.Machine.Memory.Locked

-- Only constructs input data. The replay theorem reduces the file reads.
private def pack (f : ByteArray) (start : Nat) : Nat → Expr
  | 0 => Id.run do
    let mut x := 0
    for j in [:pageBytes] do
      x := (x <<< 8) + (f[start + pageBytes - 1 - j]?.getD 0).toNat
    return mkApp (mkConst ``Pages.page) (mkRawNatLit x)
  | n+1 =>
    if start >= f.size then mkApp (mkConst ``Pages.page) (mkRawNatLit 0)
    else
      let mid := start + (pageBytes <<< n)
      mkApp3 (mkConst ``Pages.fork) (mkRawNatLit mid) (pack f start n) (pack f mid n)

set_option maxHeartbeats 0
run_cmd do
  let f ← IO.FS.readBinFile (← IO.getEnv "KLEAN_ELF").get!
  let some img := Image.parse f false | throwError "invalid ELF load segments"
  let mut selected : Array Span := #[]
  for line in ("CANDIDATES".splitOn " ").filter (· != "") do
    let [p, n] := line.splitOn "," | throwError "expected a span"
    let pc := p.toNat!
    let size := n.toNat!
    if Solver.Isa.Jit.Elf.backed img (BitVec.ofNat 64 pc) size then
      let some g := Image.find img pc | throwError "missing segment"
      let start := pc - g.base
      let bs := (g.data.extract start (start + size)).data.toList
      if check bs then
        selected := selected.push (pc, bs)
      else
        IO.println s!"open {pc} encoding"
    else
      IO.println s!"open {pc} executable_window"
  let tree := pack f 0 (Nat.log2 (f.size / pageBytes) + 1)
  let file := mkApp2 (mkConst ``File.mk) (mkRawNatLit f.size) tree
  Lean.Elab.Command.liftCoreM do
    addDecl (.defnDecl {
      name := `inputFile, levelParams := [], type := mkConst ``File, value := file
      hints := .regular 1, safety := .safe })
    addDecl (.defnDecl {
      name := `selectedSpans, levelParams := [], type := toTypeExpr (List (Nat × List UInt8))
      value := toExpr selected.toList, hints := .regular 1, safety := .safe })
  for (pc, bs) in selected do
    IO.println s!"span {pc} {bs.map UInt8.toNat}"

theorem certificate : Closed inputFile selectedSpans :=
  verified _ _ (by decide +kernel)

run_cmd do
  unless Klean.constantOk (← Lean.getEnv) `certificate do
    throwError "certificate failed axiom audit"
  IO.println "audited"
"""


def inventory(path):
    """Collect distinct LOCK addresses. Disassembly text labels debt only."""
    sites = {}
    with subprocess.Popen(["objdump", "-dw", path], stdout=subprocess.PIPE,
                          env=dict(os.environ, LC_ALL="C")) as proc:
        for line in proc.stdout:
            parts = line.split(b"\t")
            if len(parts) < 3 or not parts[0].endswith(b":"):
                continue
            words = parts[2].split()
            if words[:1] != [b"lock"]:
                continue
            pc = int(parts[0][:-1], 16)
            raw = bytes.fromhex(parts[1].decode("ascii"))
            name = words[1].decode("ascii") if len(words) > 1 else "unknown"
            if not raw or sites.setdefault(pc, (raw, name)) != (raw, name):
                raise ValueError("empty or conflicting instruction proposal")
        if proc.wait():
            raise ValueError("disassembly failed")
    return sites


def replay(path):
    digest = sha256(path.read_bytes()).hexdigest()
    sites = inventory(path)
    pairs = " ".join(f"{pc},{len(raw)}" for pc, (raw, _) in sorted(sites.items()))
    code = REPLAY.replace("CANDIDATES", pairs)
    result = subprocess.run(["lake", "env", "lean", "-j2", "-s65536", "-DwarningAsError=true",
                             "--stdin"], input=code, text=True, stdout=subprocess.PIPE,
                            env=dict(os.environ, KLEAN_ELF=str(path)), cwd=ROOT)
    lines = result.stdout.splitlines()
    if result.returncode or not lines or lines[-1] != "audited":
        print(result.stdout[-4000:], file=sys.stderr)
        raise ValueError("linked certificate or axiom audit failed")
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError("input changed during replay")
    entries, debt = {}, {}
    for line in lines[:-1]:
        label, address, data = line.split(" ", 2)
        pc = int(address)
        if pc in entries or pc in debt or pc not in sites:
            raise ValueError("duplicate or unexpected replay address")
        if label == "open" and data in ("encoding", "executable_window"):
            debt[pc] = data
            continue
        raw = bytes(json.loads(data))
        if label != "span" or raw != sites[pc][0]:
            raise ValueError("replay differs from proposed executable bytes")
        entries[pc] = dict(pc=hex(pc), bytes=raw.hex())
    if len(entries) + len(debt) != len(sites):
        raise ValueError("incomplete replay inventory")
    count = len(entries)
    rejected = Counter(name for pc, (_, name) in sites.items() if pc not in entries)
    return dict(property="Locked memory update and single-location TSO path with interrupts",
                unit="distinct linked LOCK instruction address", elf_sha256=digest,
                replay_sha256=sha256(code.encode()).hexdigest(),
                theorem="Solver.Machine.Memory.Locked.verified", residual=[],
                tiers=dict(Extracted=len(sites), LocallyCertified=count,
                           ConditionallyMachineVerified=count, ClosedForProperty=count),
                rejected_by_mnemonic=dict(sorted(rejected.items())), open_reasons=Counter(debt.values()),
                entries=list(entries.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    image = args.elf.resolve()
    if args.json and args.json.exists() and args.json.samefile(image):
        parser.error("receipt must be separate from input")
    report = replay(image)
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "entries"}))


if __name__ == "__main__":
    main()
