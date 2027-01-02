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
from struct import unpack_from
import subprocess
import sys


class Elf:
    def __init__(self, path):
        self.path = path
        self.data = path.read_bytes()
        ident, self.kind, machine = unpack_from("<16sHH", self.data)
        if (ident[:7] != b"\x7fELF\x02\x01\x01" or machine != 62
                or self.kind not in (1, 2, 3)):
            raise ValueError(f"{path}: expected little-endian x86-64 ELF")
        offset, _, _, _, _, stride, count, names = unpack_from("<QI6H", self.data, 40)
        if stride < 64 or not 0 < names < count:
            raise ValueError(f"{path}: invalid or extended section table")
        self.sections = [unpack_from("<IIQQQQIIQQ", self.data, offset + i * stride)
                         for i in range(count)]
        strings = self.section(names)
        indices = [i for i, s in enumerate(self.sections)
                   if strings[s[0]:].split(b"\0", 1)[0] == b".text"]
        if len(indices) != 1:
            raise ValueError(f"{path}: expected one .text section")
        self.index = indices[0]
        _, kind, flags, self.base, *_ = self.sections[self.index]
        if kind != 1 or flags & 6 != 6:
            raise ValueError(f"{path}: .text is not allocated executable data")
        self.text = self.section(self.index)
        self.symbols = defaultdict(set)
        self.functions = defaultdict(set)
        for i, s in enumerate(self.sections):
            if s[1] not in (2, 11):
                continue
            table = self.section(i)
            strings = self.section(s[6])
            if s[9] != 24 or len(table) % 24:
                raise ValueError(f"{path}: invalid symbol table")
            for pos in range(0, len(table), 24):
                name, info, _, idx, value, size = unpack_from("<IBBHQQ", table, pos)
                if idx == self.index and info & 15 == 2 and size and self.kind != 1:
                    label = strings[name:strings.index(0, name)]
                    self.functions[value, size].add((label, i, pos // 24))
                # A linker can give hidden definitions local binding.
                if idx == self.index and name and (self.kind != 1 or info >> 4 in (1, 2)):
                    self.symbols[strings[name:strings.index(0, name)]].add(value)

    def source_for_symbol(self, pc, size, name):
        """Return the absolute source shared by both ends of a linked function."""
        first, last = json.loads(subprocess.check_output([
            "llvm-symbolizer", f"--obj={self.path}", "--output-style=JSON", "--verbose",
            "--no-inlines", hex(pc), hex(pc + size - 1)]))
        start, = first["Symbol"]
        end, = last["Symbol"]
        source = start.get("StartFileName", "")
        if (not Path(source).is_absolute() or any(
                frame.get("FunctionName") != name or frame.get("StartFileName") != source
                or int(frame.get("StartAddress") or "0", 16) != pc for frame in (start, end))):
            raise ValueError(f"missing linked source for {name}")
        return source

    def section(self, index):
        start, size = self.sections[index][4:6]
        if start + size > len(self.data):
            raise ValueError(f"{self.path}: truncated section")
        return self.data[start:start + size]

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
        for i, s in enumerate(obj.sections):
            if s[1] not in (4, 9) or s[7] != obj.index:
                continue
            data = obj.section(i)
            for pos in range(0, len(data), 24 if s[1] == 4 else 16):
                off, kind = unpack_from("<QI", data, pos)
                width = {1: 8, 2: 4, 4: 4, 10: 4, 11: 4}.get(kind)
                if width is None or off + width > len(linked):
                    raise ValueError("unsupported text relocation")
                relocated.update(range(off, off + width))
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
