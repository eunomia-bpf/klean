"""Compare ELF64 proposals with LLVM's independent structured ELF dump.

Set CROSSLAYER_TARGET_DIR to include installed linked images.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from elftools.elf.enums import ENUM_ST_INFO_BIND, ENUM_ST_INFO_TYPE, ENUM_ST_SHNDX

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from extractor.elf.extract_asm_regions import Elf
from extractor.elf.pyelf import ELF64
from solver.isa import elf_projection, linked, pointers


class ReaderTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.obj, self.exe = Path(tmp.name) / "code.o", Path(tmp.name) / "image"
        subprocess.run(["clang", "-c", "-x", "assembler", "-", "-o", self.obj],
                       check=True, text=True, input="""
.text
.globl entry, alias_entry, target
.type entry,@function
.type alias_entry,@function
entry:
alias_entry:
    call target
    ret
.size entry, .-entry
.type target,@function
target: ret
.size target, .-target
.data
.balign 8
slot: .quad target
.bss
.space 64
""")
        subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,--build-id,-e,entry",
                        self.obj, "-o", self.exe], check=True)

    def check_dump(self, path):
        tool = shutil.which("llvm-readobj-19") or "llvm-readobj"
        dump, = json.loads(subprocess.check_output([
            tool, "--elf-output-style=JSON", "--file-headers", "--program-headers", "--sections",
            "--symbols", "--dyn-symbols", "--notes", "--relocations", "--expand-relocs", path]))
        raw = path.read_bytes()
        elf = ELF64(raw)
        self.assertEqual(elf.machine, dump["ElfHeader"]["Machine"]["Name"])
        self.assertEqual(elf.entry, dump["ElfHeader"]["Entry"])
        ids = [n["Build ID"] for section in dump["NoteSections"]
               for n in section["NoteSection"]["Notes"] if "Build ID" in n]
        self.assertEqual(ids, [elf.build_id] if elf.build_id else [])

        loads = {i: row["ProgramHeader"] for i, row in enumerate(dump["ProgramHeaders"])
                 if row["ProgramHeader"]["Type"]["Name"] == "PT_LOAD"}
        self.assertEqual([i for i, _ in elf.loads()], list(loads))
        for i, ph in elf.loads():
            hdr = loads[i]
            addr, off, size = hdr["VirtualAddress"], hdr["Offset"], hdr["FileSize"]
            self.assertEqual((ph["p_paddr"], ph["p_memsz"], ph["p_flags"]),
                             (hdr["PhysicalAddress"], hdr["MemSize"], hdr["Flags"]["Value"]))
            self.assertEqual(elf.file_offset(addr, size), off)
            self.assertEqual(elf.read(addr, size), raw[off:off + size])

        sections = [row["Section"] for row in dump["Sections"]]
        self.assertEqual(list(elf.section_headers()), [
            (s["Name"]["Value"], s["Type"]["Value"], s["Flags"]["Value"], s["Address"],
             s["Offset"], s["Size"], s["Link"], s["Info"], s["AddressAlignment"], s["EntrySize"])
            for s in sections])
        tables = {s["Index"]: [row["Symbol"] for row in dump[key]]
                  for s in sections for name, key in ((".symtab", "Symbols"), (".dynsym", "DynamicSymbols"))
                  if s["Name"]["Name"] == name}
        symbols = list(elf.symbols())
        self.assertEqual(len(symbols), sum(map(len, tables.values())))
        for sym in symbols:
            ref = tables[sym.table][sym.slot]
            self.assertEqual((sym.name, sym.value, sym.size, ENUM_ST_INFO_TYPE.get(sym.type, sym.type),
                              ENUM_ST_INFO_BIND.get(sym.binding, sym.binding),
                              ENUM_ST_SHNDX.get(sym.section, sym.section)),
                             (ref["Name"]["Name"], ref["Value"], ref["Size"], ref["Type"]["Value"],
                              ref["Binding"]["Value"], ref["Section"]["Value"]))
        expected = []
        for group in dump["Relocations"]:
            s = sections[group["SectionIndex"]]
            for item in group["Relocs"]:
                rel = item["Relocation"]
                sym = tables[s["Link"]][rel["Symbol"]["Value"]]
                addend = rel.get("Addend")
                if addend is not None and addend >= 1 << 63:
                    addend -= 1 << 64
                expected.append((rel["Offset"], sym["Name"]["Name"], sym["Value"],
                                 rel["Type"]["Value"], addend, s["Info"]))
        self.assertEqual(list(elf.relocations()), expected)

    def test_parity(self):
        paths = [self.obj, self.exe]
        if root := os.getenv("CROSSLAYER_TARGET_DIR"):
            paths.extend(Path(root) / name for name in ("busybox_unstripped", "libc.so", "vmlinux"))
        for path in paths:
            with self.subTest(image=path.name):
                self.check_dump(path)

    def test_assembly_and_linked_entries(self):
        obj, image = Elf(self.obj), Elf(self.exe)
        rel, = obj.elf.relocations(obj.index)
        self.assertEqual(rel, (1, "target", 6, 4, -4, obj.index))
        self.assertEqual(image.locate(obj), (image.base, image.text))
        start = image.base
        self.assertEqual(linked.inventory(self.exe), {(start, 6): {"entry"}, (start + 6, 1): {"target"}})
        self.assertEqual(list(elf_projection.entries(self.exe)),
                         [(start, 6, ["alias_entry", "entry"]), (start + 6, 1, ["target"])])
        self.assertEqual([s.value for s in image.elf.functions()], [start, start, start + 6])
        self.assertIn(image.index, [i for i, _ in image.elf.executable_sections()])
        self.assertEqual([i for i, _ in image.elf.sections(address=start, flags=6)], [image.index])
        slots, functions = pointers.inventory(image.data, {start + 6})
        self.assertEqual(slots, {image.elf.get_section_by_name(".data")["sh_addr"]: start + 6})
        for key, refs in image.functions.items():
            self.assertEqual(functions[key], min(refs)[1:])
        for physical in (True, False):
            loads, _ = pointers.load_map(image.data, self.exe, physical=physical)
            self.assertEqual(loads, {i: (p["p_paddr" if physical else "p_vaddr"], p["p_offset"],
                                         p["p_filesz"], p["p_flags"]) for i, p in image.elf.loads()})

    def test_versioned_dynamic_functions(self):
        script = self.obj.with_suffix(".map")
        script.write_text("LIB_1 { global: entry; local: *; };")
        subprocess.run(["clang", "-shared", "-nostdlib", "-Wl,--version-script=" + str(script),
                        "-Wl,-s", self.obj, "-o", self.exe], check=True)
        self.assertEqual([s.name for s in ELF64(self.exe).functions()], ["entry"])
        self.assertEqual(list(linked.inventory(self.exe).values()), [{"entry@@LIB_1"}])
        self.assertEqual([names for _, _, names in elf_projection.entries(self.exe)], [["entry@@LIB_1"]])

    def test_reject_unbacked_ranges(self):
        image = ELF64(self.exe)
        bss = image.get_section_by_name(".bss")["sh_addr"]
        for address, size in ((bss, 1), (bss - 1, 2), (image.entry, -1)):
            with self.assertRaises(ValueError):
                image.read(address, size)
        with self.assertRaises(ValueError):
            ELF64(image.data[:-1])


if __name__ == "__main__":
    unittest.main()
