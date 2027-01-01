"""Replay complete fixed-address x86-64 leaves against an ELF64 file."""

import argparse
from collections import defaultdict
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]

# Only decimal address/size pairs enter Lean source. Names label the receipt.
REPLAY = r"""
import Solver.Machine.Memory.Return
import Solver.AxiomGate

open Lean Solver.Machine Solver.Machine.Memory.Linked Solver.Machine.Memory.Leaf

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
  for line in ("CANDIDATES".splitOn " ") do
    let [p, n] := line.splitOn "," | throwError "expected a span"
    let pc := p.toNat!
    let size := n.toNat!
    if Solver.Isa.Jit.Elf.backed img (BitVec.ofNat 64 pc) size then
      let some g := Image.find img pc | throwError "missing segment"
      let start := pc - g.base
      let bs := (g.data.extract start (start + size)).data.toList
      if bs.getLast? == some 0xc3 && check bs then
        selected := selected.push (pc, bs)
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
    """Count each defined function address once. Reject conflicting extents."""
    rows = subprocess.check_output(["readelf", "-Ws", path], text=True, errors="replace",
                                   env=dict(os.environ, LC_ALL="C"))
    symbols = defaultdict(lambda: defaultdict(set))
    for line in rows.splitlines():
        fields = line.split(maxsplit=7)
        if len(fields) < 7 or fields[3] != "FUNC" or fields[6] == "UND":
            continue
        pc, size = int(fields[1], 16), int(fields[2], 0)
        symbols[pc][size].add(fields[7] if len(fields) == 8 else "")
    if not symbols:
        raise ValueError("no defined function symbols")
    return symbols


def replay(path):
    digest = sha256(path.read_bytes()).hexdigest()
    symbols = inventory(path)
    candidates = {pc: next(iter(sizes)) for pc, sizes in sorted(symbols.items())
                  if len(sizes) == 1 and 0 not in sizes}
    if not candidates:
        raise ValueError("no unambiguous nonempty function spans")
    pairs = " ".join(f"{pc},{n}" for pc, n in candidates.items())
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
    entries = {}
    for line in lines[:-1]:
        label, address, data = line.split(" ", 2)
        pc, raw = int(address), bytes(json.loads(data))
        if label != "span" or pc in entries or candidates.get(pc) != len(raw):
            raise ValueError("invalid linked receipt")
        entries[pc] = dict(pc=hex(pc), names=sorted(symbols[pc][len(raw)]), bytes=raw.hex())
    count = len(entries)
    return dict(property="Bounded read-only leaf return and masked interrupt exclusion",
                unit="distinct linked function address", elf_sha256=digest,
                replay_sha256=sha256(code.encode()).hexdigest(),
                theorem="Solver.Machine.Memory.Leaf.verified", residual=[],
                tiers=dict(Extracted=len(symbols), LocallyCertified=count,
                           ConditionallyMachineVerified=count, ClosedForProperty=count),
                distinct_bodies=len({row["bytes"] for row in entries.values()}),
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
