#!/usr/bin/env python3
"""Count which x86-64 instruction forms `Solver.Binary.decode` rejects.

Reads the instruction boundaries `objdump` reports in the executable
sections of an ELF64 file, runs each instruction through
`tests/binary/decode_lines.lean`, and prints the rejected counts by
mnemonic with one example encoding each. Accepted plus rejected equals
the number of instructions read. An input without executable sections
fails.

Usage: python3 tests/binary/decode_inventory.py FILE
"""
import re
import shutil
import signal
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def executable_sections(path):
    objdump = shutil.which("objdump")
    if not objdump:
        sys.exit("objdump is required")
    result = subprocess.run([objdump, "-h", path], capture_output=True,
                            text=True, check=True)
    sections = []
    for line in result.stdout.splitlines():
        parts = line.split()
        if len(parts) >= 6 and parts[0].isdigit() and parts[1].startswith("."):
            sections.append((parts[1], parts[2], parts[4], parts[5]))
        elif parts and parts[0] == "CONTENTS," and "CODE" in parts:
            sections[-1] = (*sections[-1], True)
    return [s for s in sections if len(s) == 5]


def instructions(path, sections):
    objdump = shutil.which("objdump")
    names = {name for name, *_ in sections}
    result = subprocess.run([objdump, "-d", path], capture_output=True,
                            text=True, check=True)
    current = None
    for line in result.stdout.splitlines():
        header = re.match(r"^Disassembly of section (\S+):", line)
        if header:
            current = header.group(1)
            continue
        if current in names:
            # Instruction lines are "addr:\tBYTES\tmnemonic ..."; lines with
            # only a byte field are data objdump could not disassemble.
            fields = line.split("\t")
            if len(fields) >= 3 and fields[1].strip():
                yield fields[1].replace(" ", ""), fields[2].split()[0]


def mnemonic(repr_text):
    if repr_text == "trap":
        return "trap"
    if repr_text.startswith("X86.Op."):
        return repr_text[len("X86.Op."):].split(" ", 1)[0]
    return repr_text.split(" ", 1)[0]


def accepted(codes):
    """Return the set of hex encodings `Solver.Binary.decode` accepts."""
    result = subprocess.run(["lake", "env", "lean", "--run",
                             "tests/binary/decode_lines.lean"], cwd=ROOT,
                            input="".join(code + "\n" for code in codes),
                            check=True, capture_output=True, text=True)
    return {line.split("\t", 1)[0] for line in result.stdout.splitlines()}


def main():
    if len(sys.argv) != 2:
        sys.exit(f"usage: {sys.argv[0]} FILE")
    path = sys.argv[1]
    if not Path(path).is_file():
        sys.exit(f"not a file: {path}")
    sections = executable_sections(path)
    if not sections:
        sys.exit(f"no executable sections in {path}")
    rows = list(instructions(path, sections))
    if not rows:
        sys.exit(f"no instructions found in executable sections of {path}")
    keep = accepted([code for code, _ in rows])
    accepted_count = sum(code in keep for code, _ in rows)
    rejected = [(code, name) for code, name in rows if code not in keep]
    by_name = Counter(name for _, name in rejected)
    examples = {}
    for code, name in rejected:
        examples.setdefault(name, code)
    print(f"{path}: {len(rows)} instructions, {accepted_count} accepted, "
          f"{len(rejected)} rejected")
    for name in sorted(by_name, key=lambda n: (-by_name[n], n)):
        print(f"{by_name[name]} {name} e.g. {examples[name]}")
    return 0


if __name__ == "__main__":
    signal.signal(signal.SIGPIPE, signal.SIG_DFL)
    sys.exit(main())
