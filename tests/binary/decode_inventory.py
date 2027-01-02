#!/usr/bin/env python3
"""Report which x86-64 instruction forms `Solver.Binary.decode` rejects.

Reads the instruction boundaries `objdump` reports in the executable
sections of an ELF64 file, runs each instruction's bytes through
`tests/binary/decode_lines.lean`, and prints rejected counts by mnemonic,
with one example encoding per mnemonic. No target names appear here: the
input file and the mnemonics are read from `objdump` output.

Accepted plus rejected always equals the number of instructions read.
An input without executable sections fails.

Usage: python3 tests/binary/decode_inventory.py FILE
"""

import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

# objdump -d line: address, tab, byte tokens, tab, mnemonic and operands.
INSN = re.compile(r"^\s*[0-9a-fA-F]+:\t([0-9a-fA-F ]+?)\t(\S+)")


def executable_sections(path):
    """Names of the executable sections of `path`, from `objdump -h`."""
    out = subprocess.run(["objdump", "-h", str(path)], check=True,
                         capture_output=True, text=True).stdout
    names = []
    pending = None
    for line in out.splitlines():
        match = re.match(r"\s*\d+\s+(\S+)\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+"
                         r"[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+\S+", line)
        if match:
            pending = match.group(1)
        elif " CODE" in line and pending:
            names.append(pending)
            pending = None
    return names


def instructions(path, sections):
    """(hex bytes, mnemonic) pairs for every instruction objdump lists
    in the given sections, in the order objdump reports them."""
    wanted = set(sections)
    found = []
    section = None
    dis = subprocess.run(["objdump", "-d", str(path)], check=True,
                         capture_output=True, text=True).stdout
    for line in dis.splitlines():
        header = re.match(r"^Disassembly of section (\S+):", line)
        if header:
            section = header.group(1)
            continue
        if section in wanted:
            match = INSN.match(line)
            if match:
                found.append((match.group(1).replace(" ", ""), match.group(2)))
    return found


def accepted(hex_list):
    """Set of hex strings `Solver.Binary.decode` accepts (via
    `tests/binary/decode_lines.lean`, which prints accepted lines only)."""
    if not hex_list:
        return set()
    result = subprocess.run(["lake", "env", "lean", "-j1", "--run",
                             "tests/binary/decode_lines.lean"],
                            input="\n".join(hex_list) + "\n",
                            check=True, capture_output=True, text=True,
                            cwd=ROOT)
    return {line.split("\t", 1)[0] for line in result.stdout.splitlines() if line}


def main(argv):
    if len(argv) != 2:
        sys.exit(f"usage: {argv[0]} FILE")
    path = Path(argv[1])
    if not shutil.which("objdump"):
        sys.exit("objdump is required")
    try:
        sections = executable_sections(path)
    except subprocess.CalledProcessError as exc:
        sys.exit(f"objdump -h failed for {path}: {exc.stderr.strip()}")
    if not sections:
        sys.exit(f"no executable sections in {path}")
    found = instructions(path, sections)
    if not found:
        sys.exit(f"no instructions read in executable sections of {path}")
    ok = accepted([hex_bytes for hex_bytes, _ in found])
    rejected = [(hex_bytes, mnemonic) for hex_bytes, mnemonic in found
                if hex_bytes not in ok]
    counts = Counter(mnemonic for _, mnemonic in rejected)
    examples = {}
    for hex_bytes, mnemonic in rejected:
        examples.setdefault(mnemonic, hex_bytes)
    print(f"instructions: {len(found)}  accepted: {len(found) - len(rejected)}"
          f"  rejected: {len(rejected)}")
    print("rejected by mnemonic (count, example encoding):")
    for mnemonic, count in sorted(counts.items(), key=lambda item: (-item[1], item[0])):
        print(f"  {mnemonic}: {count}  e.g. {examples[mnemonic]}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
