#!/usr/bin/env python3
"""Emit JSON lines with .text bytes grouped by proposed instruction boundaries.

Usage: extract_asm_regions.py IMAGE [OBJECT ...] > regions.jsonl
       lake env lean --run tests/binary/check.lean IMAGE regions.jsonl > replay.lean
       lake env lean replay.lean

For complete functions, add --functions to extraction. This inventories
nonempty STT_FUNC ranges in linked .text, counting aliases once. Before
IMAGE on the Lean command line, use --whole for local control flow or
--direction for the direction flag. With DF clear on entry, the latter
checks that DF stays clear except at a repeat followed by CLD or at CLD
itself. It places no restriction on the destination of an indirect call.
Run either mode separately on the object manifest to include unsized code.
Use --backward on the Lean command line to check STD, REP MOVSB, CLD
fragments and enclosing overlap tests through RET, including unsized code in
.text. Use --forward to check string transfers, forward copies through
return and overlap dispatches whose target is a checked copy. Include
both regions in one manifest. Only count receipts after the emitted
file passes Lean.

With ET_REL inputs after IMAGE, map each object's text section through its
defined symbols, including zero-size aliases. Check non-relocated bytes and
always use the linked bytes for replay. Without objects, scan .text directly.
A single ET_REL file also works for local (pre-relocation) inspection.
"""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

if __package__:
    from .pyelf import ELF64
else:
    from pyelf import ELF64


class Elf:
    def __init__(self, path):
        self.path = path
        self.elf = elf = ELF64(path)
        self.data, self.kind = elf.data, elf.kind
        if (not elf.little_endian or elf["e_ident"]["EI_VERSION"] != "EV_CURRENT"
                or elf.machine != "EM_X86_64" or self.kind not in (1, 2, 3)):
            raise ValueError(f"{path}: expected little-endian x86-64 ELF")
        if not 0 < elf["e_shstrndx"] < elf["e_shnum"]:
            raise ValueError(f"{path}: invalid or extended section table")
        self.sections = list(elf.section_headers())
        indices = [i for i, _ in elf.sections(name=".text")]
        if len(indices) != 1:
            raise ValueError(f"{path}: expected one .text section")
        self.index = indices[0]
        _, kind, flags, self.base, *_ = self.sections[self.index]
        if kind != 1 or flags & 6 != 6:
            raise ValueError(f"{path}: .text is not allocated executable data")
        self.text = self.section(self.index)
        self.symbols = defaultdict(set)
        self.functions = defaultdict(set)
        for sym in elf.symbols():
            if sym.section != self.index:
                continue
            if sym.type == "STT_FUNC" and sym.size and self.kind != 1:
                self.functions[sym.value, sym.size].add((sym.raw_name, sym.table, sym.slot))
            # A linker can give hidden definitions local binding.
            if sym.raw_name and (self.kind != 1 or sym.binding in ("STB_GLOBAL", "STB_WEAK")):
                self.symbols[sym.raw_name].add(sym.value)

    def source_for_symbol(self, pc, size, name):
        """Return endpoint source evidence, allowing exact ELF aliases."""
        first, last = json.loads(subprocess.check_output([
            "llvm-symbolizer", f"--obj={self.path}", "--output-style=JSON", "--verbose",
            "--no-inlines", hex(pc), hex(pc + size - 1)]))
        start, = first["Symbol"]
        end, = last["Symbol"]
        aliases = {symbol.decode() for symbol, _, _ in self.functions[pc, size]}
        for frame in (start, end):
            if ((frame.get("FunctionName") and frame["FunctionName"] not in aliases)
                    or (frame.get("StartAddress") and int(frame["StartAddress"], 16) != pc)):
                raise ValueError(f"conflicting linked symbol for {name}")
        source = start.get("StartFileName")
        if source != end.get("StartFileName"):
            raise ValueError(f"conflicting source endpoints for {name}")
        return source

    def section(self, index):
        return self.elf.section_data(index)

    def locate(self, obj):
        if obj.kind != 1 or self.kind == 1:
            raise ValueError("expected a linked image followed by relocatable objects")
        bases = [{dest - src for dest in self.symbols[name] for src in addresses}
                 for name, addresses in obj.symbols.items() if name in self.symbols]
        if not bases or len(candidates := set.intersection(*bases)) != 1:
            raise ValueError("ambiguous or missing symbol anchors")
        base = candidates.pop()
        start = base - self.base
        if start < 0 or start + len(obj.text) > len(self.text):
            raise ValueError("object extent outside linked text")
        linked = self.text[start:start + len(obj.text)]
        relocated = set()
        for rel in obj.elf.relocations(obj.index):
            width = {1: 8, 2: 4, 4: 4, 10: 4, 11: 4}.get(rel.r_type)
            if width is None or rel.offset + width > len(linked):
                raise ValueError("unsupported text relocation")
            relocated.update(range(rel.offset, rel.offset + width))
        if any(a != b and i not in relocated
               for i, (a, b) in enumerate(zip(obj.text, linked))):
            raise ValueError("unexplained linked text difference")
        return base, linked

    def boundaries(self):
        # Only addresses and lengths are proposals. Never consume mnemonics.
        proc = subprocess.Popen(["objdump", "-dwz", "-j", ".text", "--", str(self.path)],
                                stdout=subprocess.PIPE)
        cuts = {}
        with proc:
            for line in proc.stdout:
                parts = line.split(b"\t")
                if len(parts) >= 3 and parts[0].endswith(b":"):
                    cuts[int(parts[0][:-1], 16)] = len(parts[1].split())
        if proc.returncode:
            raise ValueError(f"{self.path}: disassembly failed")
        return cuts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("objects", type=Path, nargs="*")
    parser.add_argument("--functions", action="store_true",
                        help="emit distinct sized function ranges in linked .text")
    args = parser.parse_args()
    image = Elf(args.image)
    if args.functions and (args.objects or not image.functions):
        parser.error("--functions requires one linked image with sized functions")
    cuts = image.boundaries()
    digest = sha256(image.data).hexdigest()
    print(f"image sha256 {digest}", file=sys.stderr)
    failures = 0
    if args.functions:
        print(f"Extracted={len(image.functions)} distinct function ranges", file=sys.stderr)
    items = sorted(image.functions) if args.functions else args.objects or [args.image]
    for item in items:
        symbol = None
        name = args.image.name
        try:
            if args.functions:
                pc, size = item
                label, table, slot = min(image.functions[item])
                name = label.decode(errors="replace")
                symbol = [table, slot]
                start = pc - image.base
                if start < 0 or start + size > len(image.text):
                    raise ValueError("function outside linked text")
                data = image.text[start:start + size]
            elif args.objects:
                path = item
                name = path.name
                obj = Elf(path)
                if not obj.text:
                    print(f"{path.name}: empty text", file=sys.stderr)
                    continue
                pc, data = image.locate(obj)
            else:
                pc, data = image.base, image.text
            chunks = []
            off = 0
            while off < len(data):
                length = cuts.get(pc + off, 0)
                if not 0 < length <= min(15, len(data) - off):
                    raise ValueError(f"missing or invalid cut at {pc + off:#x}")
                chunks.append(list(data[off:off + length]))
                off += length
            print(json.dumps(dict(name=name, pc=pc, size=len(data), symbol=symbol, chunks=chunks,
                                  offset=image.sections[image.index][4] + pc - image.base,
                                  linked=image.kind != 1, sha256=digest)))
        except ValueError as error:
            print(f"{name}: {error}", file=sys.stderr)
            failures += 1
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
