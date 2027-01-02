#!/usr/bin/env python3
"""Report which x86-64 instruction forms `Solver.Binary.decode` rejects.

Reads the instruction boundaries `objdump` reports in the executable
sections of an ELF64 file, runs each instruction's bytes through
`tests/binary/decode_lines.lean`, and prints rejected counts by
objdump mnemonic, with one example encoding per mnemonic. Accepted
instructions (any decoded output, including `trap`) are not rejected.

Usage: python3 tests/binary/decode_inventory.py <elf64-file>

Accepted plus rejected must equal the number of instructions read.
An input without executable sections fails.
"""
from collections import Counter, OrderedDict
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]

OBJDUMP_LINE = re.compile(r"\s*([0-9a-f]+):\t([0-9a-f ]+?)\s*\t(.*)")
PREFIXES = {
    "lock", "rep", "repz", "repnz", "data16", "addr32", "rex", "rex.w",
    "rex.r", "rex.x", "rex.b", "rex.wr", "rex.wb", "rex.wrxb", "rex.wrx",
    "rex.wb", "cs", "ds", "es", "ss", "fs", "gs", "bnd",
}


def executable_sections(path):
    """Return [(name, address, size)] for ALLOC+EXEC sections of an ELF64 file."""
    readelf = shutil.which("readelf")
    if not readelf:
        sys.exit("readelf is required")
    result = subprocess.run([readelf, "-SW", path],
                            capture_output=True, text=True)
    if result.returncode:
        sys.exit(f"{path}: not an ELF file ({result.stderr.strip().splitlines()[-1] if result.stderr.strip() else 'readelf failed'})")
    out = result.stdout
    sections = []
    for line in out.splitlines():
        match = re.match(
            r"\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+([0-9a-f]+)\s+([0-9a-f]+)\s+"
            r"([0-9a-f]+)\s+\d+\s+([A-Z]*)", line)
        if match and "X" in match.group(5):
            sections.append((match.group(1), int(match.group(2), 16),
                             int(match.group(4), 16)))
    return sections


def disassemble(path, sections):
    """Return [(address, bytes, mnemonic)] for every instruction objdump finds."""
    objdump = shutil.which("objdump")
    if not objdump:
        sys.exit("objdump is required")
    ranges = [(address, address + size) for _, address, size in sections]
    out = subprocess.run(
        [objdump, "-d", "-M", "intel", "--start-address=%d" % ranges[0][0],
         "--stop-address=%d" % ranges[-1][1], path],
        check=True, capture_output=True, text=True).stdout
    found = []
    for line in out.splitlines():
        match = OBJDUMP_LINE.match(line)
        if not match:
            continue
        address = int(match.group(1), 16)
        if not any(lo <= address < hi for lo, hi in ranges):
            continue
        words = match.group(3).split()
        while words and words[0].lower() in PREFIXES:
            words.pop(0)
        if words:
            found.append((address, bytes.fromhex(match.group(2)), words[0]))
    return found


def accepted(hex_strings):
    """Hex strings that `Solver.Binary.decode` accepts (any output row)."""
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "tests/binary/decode_lines.lean"],
        cwd=ROOT, input="".join(s + "\n" for s in hex_strings),
        check=True, capture_output=True, text=True)
    return {line.split("\t", 1)[0] for line in result.stdout.splitlines() if line}


def main(argv):
    if len(argv) != 2:
        sys.exit("usage: python3 tests/binary/decode_inventory.py <elf64-file>")
    path = argv[1]
    sections = executable_sections(path)
    if not sections:
        sys.exit(f"no executable sections in {path}")
    found = disassemble(path, sections)
    if not found:
        sys.exit(f"no instructions found in executable sections of {path}")
    accepted_set = accepted([code.hex() for _, code, _ in found])
    rejected = OrderedDict()
    for _, code, mnemonic in found:
        if code.hex() not in accepted_set:
            rejected.setdefault(mnemonic, [0, code.hex()])
            rejected[mnemonic][0] += 1
    total_rejected = sum(count for count, _ in rejected.values())
    accepted_count = len(found) - total_rejected
    print(f"{path}: {len(found)} instructions "
          f"({accepted_count} accepted, {total_rejected} rejected)")
    for mnemonic, (count, example) in sorted(
            rejected.items(), key=lambda item: (-item[1][0], item[0])):
        print(f"{mnemonic}: {count} rejected, example {example}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
