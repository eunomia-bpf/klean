"""Replay masked interrupt exclusion on x86-64 instruction graphs against an ELF64 file."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys

from linked import ROOT, digest, inventory, propose

# The disassembler supplies widths. Only numeric data enters the declarations.
REPLAY = r"""
import Solver.Machine.Interrupt.Linked
import Solver.AxiomGate
import Solver.Isa.Jit.Elf

open Lean Solver.Machine Solver.Machine.Memory.Linked Solver.Machine.Interrupt.Linked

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
  let mut selected : Array Interrupt.Linked.Region := #[]
  for line in ← IO.FS.lines (← IO.getEnv "KLEAN_SPANS").get! do
    let some (pc :: widths) := (line.splitOn " ").mapM String.toNat?
      | throwError "invalid partition"
    let size := widths.sum
    unless pc < 2^64 && Solver.Isa.Jit.Elf.backed img (BitVec.ofNat 64 pc) size do
      IO.println s!"open {pc} {size} executable_window"
      continue
    let some g := Image.find img pc | throwError "missing segment"
    let mut offset := pc - g.base
    let mut chunks := #[]
    for w in widths do
      let bs := (g.data.extract offset (offset + w)).data.toList
      unless ordinary bs do break
      chunks := chunks.push bs
      offset := offset + w
    if offset == pc - g.base + size then
      selected := selected.push (pc, chunks.toList)
      IO.println s!"span {pc} {size} {chunks.toList.map (List.map UInt8.toNat)}"
    else
      IO.println s!"open {pc} {size} instruction"
  let tree := pack f 0 (Nat.log2 (f.size / pageBytes) + 1)
  let file := mkApp2 (mkConst ``File.mk) (mkRawNatLit f.size) tree
  Lean.Elab.Command.liftCoreM do
    addDecl (.defnDecl {
      name := `inputFile, levelParams := [], type := mkConst ``File, value := file
      hints := .regular 1, safety := .safe })
    -- Each conversion is checked separately to bound the reduction cache.
    let listTy := toTypeExpr (List (Nat × List (List UInt8)))
    let mut rs := toExpr ([] : List (Nat × List (List UInt8)))
    let mut proof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr true)
    let mut start := 0
    for i in [:selected.size + 1] do
      if i < selected.size && i - start < 64 then continue
      let batch := Name.mkSimple s!"batch{i}"
      let cert := Name.mkSimple s!"checked{i}"
      let part := toExpr (selected.extract start i).toList
      addDecl (.defnDecl {
        name := batch, levelParams := [], type := listTy, value := part
        hints := .regular 1, safety := .safe })
      let claim := mkApp2 (mkConst ``Interrupt.Linked.check) (mkConst `inputFile) (mkConst batch)
      addDecl (.thmDecl {
        name := cert, levelParams := []
        type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) claim (toExpr true)
        value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr true) })
      if start == 0 then
        rs := mkConst batch
        proof := mkConst cert
      else
        proof := mkApp5 (mkConst ``check_append) (mkConst `inputFile) rs (mkConst batch)
          proof (mkConst cert)
        rs := mkApp3 (mkConst ``List.append [0]) (mkConst ``Interrupt.Linked.Region) rs (mkConst batch)
      start := i
    addDecl (.defnDecl {
      name := `regions, levelParams := [], type := listTy, value := rs
      hints := .regular 1, safety := .safe })
    addDecl (.thmDecl {
      name := `certificate, levelParams := []
      type := mkApp2 (mkConst ``Closed) (mkConst `inputFile) (mkConst `regions)
      value := mkApp3 (mkConst ``verified) (mkConst `inputFile) (mkConst `regions) proof })

run_cmd do
  unless Klean.constantOk (← Lean.getEnv) `certificate do
    throwError "certificate failed axiom audit"
  IO.println "audited"
"""


def replay(elf, work):
    elf, work = elf.resolve(), work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    original = digest(elf)
    ranges = inventory(elf)
    spans = work / "spans.txt"
    proposals = propose(elf, ranges, spans, require_exit=False)
    debt = Counter(no_complete_partition=len(ranges) - len(proposals))
    proof = work / "Replay.lean"
    proof.write_text(REPLAY)
    result = subprocess.run(["lake", "env", "lean", "-j2", "-s131072", "-DwarningAsError=true",
                             proof], text=True, stdout=subprocess.PIPE, cwd=ROOT,
                            env=dict(os.environ, KLEAN_ELF=str(elf), KLEAN_SPANS=str(spans)))
    lines = result.stdout.splitlines()
    if result.returncode or not lines or lines[-1] != "audited":
        print(result.stdout[-4000:], file=sys.stderr)
        raise ValueError("linked certificate or axiom audit failed")
    rows = []
    for line in lines[:-1]:
        label, address, width, data = line.split(" ", 3)
        pc, size = key = int(address), int(width)
        proposed = proposals.pop(key)
        if label == "open" and data in ("instruction", "executable_window"):
            debt[data] += 1
            continue
        parts = list(map(bytes, json.loads(data)))
        if label != "span" or parts != proposed:
            raise ValueError("replay differs from proposed executable bytes")
        rows.append(dict(pc=hex(pc), size=size, symbols=sorted(ranges[key]),
                         widths=list(map(len, parts)), bytes=b"".join(parts).hex(), residual=[]))
    if proposals or len(rows) + debt.total() != len(ranges) or digest(elf) != original:
        raise ValueError("incomplete replay or changed executable")
    receipts = work / "irq.jsonl"
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    report = dict(property="Masked interrupt exclusion on the union of decoded boundaries",
                  unit="distinct nonempty STT_FUNC range", elf_sha256=original,
                  receipts_sha256=digest(receipts), proof_sha256=digest(proof),
                  spans_sha256=digest(spans), instructions=sum(len(r["widths"]) for r in rows),
                  theorem="Solver.Machine.Interrupt.Linked.verified", open_ranges=debt,
                  tiers=dict(Extracted=len(ranges), LocallyCertified=len(rows),
                             ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows)))
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(replay(args.elf, args.work_dir)))
