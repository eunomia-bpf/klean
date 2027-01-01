#!/usr/bin/env python3
"""Report which instruction forms `Solver.Binary.decode` rejects.

Reads instruction boundaries reported by `objdump` in the executable
sections of an ELF64 file, runs each instruction's bytes through
`tests/binary/decode_lines.lean`, and prints rejected counts by mnemonic
with one example encoding each. Accepted plus rejected equals the number
of instructions read. An input without executable sections fails.

Usage: python3 tests/binary/decode_inventory.py <elf64-file>
"""
import collections
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

# objdump -d line: "  401000:\t55\t\t\tpush   rbp"
INSN_RE = re.compile(r"^\s*[0-9a-fA-F]+:\t((?:[0-9a-fA-F]{2}\s+)+?)\t(\S+)")


def executable_sections(path):
    """Names of sections flagged ALLOC+EXECINSTR by `objdump -h`."""
    proc = subprocess.run(["objdump", "-h", "--", path],
                          capture_output=True, text=True)
    if proc.returncode:
        sys.exit(f"error: {path}: not an ELF file objdump can read")
    out = proc.stdout
    names = []
    lines = out.splitlines()
    for i, line in enumerate(lines):
        fields = line.split()
        if len(fields) >= 7 and fields[0].isdigit() and fields[1] != "Idx":
            # The flags (CONTENTS, ALLOC, LOAD, EXECINSTR) are on the next line.
            nxt = lines[i + 1] if i + 1 < len(lines) else ""
            flags = [t.strip() for t in nxt.split(",")]
            if "CODE" in flags or "EXECINSTR" in flags:
                names.append(fields[1])
    return names


def objdump_instructions(path, sections):
    """Yield (mnemonic, hex-bytes) for each instruction in the sections."""
    args = ["objdump", "-d", "-M", "intel"]
    for sec in sections:
        args += ["-j", sec]
    args += ["--", path]
    out = subprocess.run(args, check=True, capture_output=True, text=True).stdout
    for line in out.splitlines():
        m = INSN_RE.match(line)
        if m:
            yield m.group(2), "".join(m.group(1).split())


def run_decoder(hexes):
    """Return the set of hex strings accepted by decode_lines.lean."""
    lean = shutil.which("lake") or "lake"
    proc = subprocess.run([lean, "env", "lean", "--run",
                           os.path.join(ROOT, "tests", "binary", "decode_lines.lean")],
                          input="\n".join(hexes) + "\n",
                          capture_output=True, text=True, check=True, cwd=ROOT)
    return {line.split("\t", 1)[0] for line in proc.stdout.splitlines() if line}


def main(argv):
    if len(argv) != 2:
        sys.exit(f"usage: {argv[0]} <elf64-file>")
    path = argv[1]
    sections = executable_sections(path)
    if not sections:
        sys.exit(f"error: {path}: no executable sections")
    instructions = list(objdump_instructions(path, sections))
    if not instructions:
        sys.exit(f"error: {path}: no instructions in executable sections")
    accepted = run_decoder([h for _, h in instructions])
    rejected = collections.Counter()
    examples = {}
    for mnemonic, hexbytes in instructions:
        if hexbytes not in accepted:
            rejected[mnemonic] += 1
            examples.setdefault(mnemonic, hexbytes)
    n_rejected = sum(rejected.values())
    print(f"total: {len(instructions)}")
    print(f"accepted: {len(instructions) - n_rejected}")
    print(f"rejected: {n_rejected}")
    for mnemonic, count in rejected.most_common():
        print(f"{count}\t{mnemonic}\t{examples[mnemonic]}")


if __name__ == "__main__":
    main(sys.argv)
