#!/usr/bin/env python3
"""Report which x86-64 instruction forms `Solver.Binary.decode` rejects.

Reads the instruction boundaries `objdump` reports in the executable
sections of an ELF64 file, runs each instruction through
`tests/binary/decode_lines.lean`, and prints rejected counts by mnemonic,
with one example encoding each. Accepted plus rejected equals the number
of instructions read.

Usage: lake build && python3 tests/binary/decode_inventory.py FILE

An input without executable sections fails.
"""
from collections import Counter
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
LINE = re.compile(r"^\s*[0-9a-f]+:\t([0-9a-f]{2}(?: [0-9a-f]{2})*)\s+\t(\S+)")


def instructions(path):
    """(hex bytes, mnemonic) for each instruction in an executable section."""
    objdump = shutil.which("objdump") or sys.exit("objdump not found")
    try:
        out = subprocess.run(
            [objdump, "-d", str(path)],
            check=True, capture_output=True, text=True).stdout
    except subprocess.CalledProcessError:
        sys.exit(f"no executable sections in {path}")
    if "Disassembly of section" not in out:
        sys.exit(f"no executable sections in {path}")
    rows = []
    in_section = False
    for line in out.splitlines():
        if line.startswith("Disassembly of section"):
            in_section = True
            continue
        if not in_section:
            continue
        if match := LINE.match(line):
            rows.append(("".join(match[1].split()), match[2]))
    if not rows:
        sys.exit(f"no executable sections in {path}")
    return rows


def accepted(rows):
    """Hex encodings `Solver.Binary.decode` accepts, one per input line."""
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "tests/binary/decode_lines.lean"],
        cwd=ROOT, input="".join(code + "\n" for code, _ in rows),
        check=True, capture_output=True, text=True)
    return {line.split("\t", 1)[0] for line in result.stdout.splitlines()}


def main(argv):
    if len(argv) != 2:
        sys.exit(f"usage: {argv[0]} FILE")
    rows = instructions(Path(argv[1]))
    ok = accepted(rows)
    rejected = Counter()
    example = {}
    for code, mnemonic in rows:
        if code not in ok:
            rejected[mnemonic] += 1
            example.setdefault(mnemonic, code)
    for mnemonic, count in rejected.most_common():
        print(f"{mnemonic}\t{count}\t{example[mnemonic]}")
    print(f"accepted {len(rows) - sum(rejected.values())} rejected "
          f"{sum(rejected.values())} total {len(rows)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
