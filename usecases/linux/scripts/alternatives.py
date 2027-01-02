#!/usr/bin/env python3
"""Report the text a boot feature selection installs at every alternative site.

Lean reads the records and instruction bytes from the ELF and applies
`Solver.Machine.Alternative`. The report is evaluated, not kernel-checked.
"""

import argparse
import struct
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PACK = ROOT / "usecases/linux/packs/alternatives.toml"

PROGRAM = """import Solver.Machine.Alternative
open Solver.Machine Solver.Machine.Alternative

def layout : Layout := {layout}

def features (n : Nat) : Bool := {features}.contains n

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the ELF path")
  let some img := Image.parse (← IO.FS.readBinFile path) false | throw (IO.userError "bad ELF")
  let some records := read layout img {table} {count} | throw (IO.userError "bad table")
  let groups := group records
  let mut same := 0
  let mut changed := 0
  let mut refused := 0
  for g in groups do
    let linked := (Image.window img (fun _ => true) g.site g.len).getD []
    match fix? layout features img groups g with
    | none =>
      refused := refused + 1
      IO.println s!"refused {{g.site}} {{hex linked}}"
    | some f =>
      if f.bytes == linked then same := same + 1
      else
        changed := changed + 1
        IO.println s!"changed {{g.site}} {{hex linked}} {{hex f.bytes}}"
  IO.println s!"records {{records.length}} sites {{groups.length}} same {{same}} changed {{changed}} refused {{refused}}"
"""


def section(data, name):
    """Address and size of a section: proposes where Lean reads the table."""
    off, = struct.unpack_from("<Q", data, 40)
    size, count, names = struct.unpack_from("<HHH", data, 58)
    headers = [struct.unpack_from("<IIQQQQ", data, off + i * size) for i in range(count)]
    strings = headers[names][4]
    for header in headers:
        start = strings + header[0]
        if data[start:data.index(b"\0", start)].decode() == name:
            return header[3], header[5]
    raise SystemExit(f"no section {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--feature", type=int, action="append", default=[],
                        help="set CPU feature bit, word*32+bit; repeatable")
    parser.add_argument("--pack", type=Path, default=PACK)
    args = parser.parse_args()
    pack = tomllib.loads(args.pack.read_text())["alternatives"]
    table, size = section(args.elf.read_bytes(), pack["section"])
    if size % pack["stride"]:
        raise SystemExit("table size is not a multiple of the record size")
    nops = ", ".join("[" + ", ".join(map(str, bytes.fromhex(n))) + "]" for n in pack["nops"])
    fields = ("stride", "site_at", "repl_at", "feature_at", "flags_at",
              "site_len_at", "repl_len_at", "invert")
    layout = "⟨" + ", ".join(str(pack[f]) for f in fields) + f", [{nops}]⟩"
    program = PROGRAM.format(layout=layout, features=sorted(set(pack["always"] + args.feature)),
                             table=table, count=size // pack["stride"])
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "Alternatives.lean"
        source.write_text(program)
        return subprocess.run(["lake", "env", "lean", "-j1", "--run", str(source),
                               str(args.elf.resolve())], cwd=ROOT).returncode


if __name__ == "__main__":
    sys.exit(main())
