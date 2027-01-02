"""ELF64 queries over one file snapshot, using pyelftools."""
from io import BytesIO
from pathlib import Path
from typing import NamedTuple

from elftools.common.exceptions import ELFError
from elftools.elf.elffile import ELFFile
from elftools.elf.enums import ENUM_E_TYPE, ENUM_SH_TYPE_AMD64
from elftools.elf.relocation import RelocationSection
from elftools.elf.sections import SymbolTableSection


class Symbol(NamedTuple):
    table: int
    slot: int
    raw_name: bytes
    value: int
    size: int
    type: str
    binding: str
    section: int | str

    @property
    def name(self):
        return self.raw_name.decode(errors="replace")


class Relocation(NamedTuple):
    offset: int
    symbol: str
    value: int
    r_type: int
    addend: int | None
    target: int


class ELF64(ELFFile):
    """Accept a path or captured bytes. Keep original table and slot indices."""

    def __init__(self, source):
        self.data = (bytes(source) if isinstance(source, (bytes, bytearray, memoryview))
                     else Path(source).read_bytes())
        try:
            super().__init__(BytesIO(self.data))
        except ELFError as exc:
            raise ValueError(str(exc)) from exc
        if self.elfclass != 64:
            raise ValueError("expected ELF64")
        self.machine, self.entry = self["e_machine"], self["e_entry"]
        self.kind = ENUM_E_TYPE.get(self["e_type"], self["e_type"])
        if self["e_shoff"]:
            if self["e_shentsize"] < self.structs.Elf_Shdr.sizeof():
                raise ValueError("invalid section table")
            if self["e_shoff"] + self.num_sections() * self["e_shentsize"] > len(self.data):
                raise ValueError("truncated section table")

    @property
    def build_id(self):
        # Linkers can combine several note sections into one.
        for section in self.iter_sections("SHT_NOTE"):
            for note in section.iter_notes():
                if note["n_name"] == "GNU" and note["n_type"] == "NT_GNU_BUILD_ID":
                    return note["n_desc"]

    def loads(self):
        return ((i, p) for i, p in enumerate(self.iter_segments()) if p["p_type"] == "PT_LOAD")

    def file_offset(self, address, size=1):
        offset = next(self.address_offsets(address, size), None)
        if size < 0 or offset is None or offset + size > len(self.data):
            raise ValueError("range outside file-backed load segments")
        return offset

    def read(self, address, size):
        start = self.file_offset(address, size)
        return self.data[start:start + size]

    def sections(self, *, name=None, address=None, kind=None, flags=0):
        """Match all requested flags and return (section index, section) pairs."""
        for i, s in enumerate(self.iter_sections()):
            if name is not None and s.name != name or kind is not None and s["sh_type"] != kind:
                continue
            if address is not None and not s["sh_addr"] <= address < s["sh_addr"] + s["sh_size"]:
                continue
            if s["sh_flags"] & flags == flags:
                yield i, s

    def executable_sections(self):
        return self.sections(flags=4)  # SHF_EXECINSTR

    def section_headers(self):
        """Numeric header tuples for existing assembly and array consumers."""
        for s in self.iter_sections():
            name, kind, *fields = s.header.values()
            yield (name, ENUM_SH_TYPE_AMD64.get(kind, kind), *fields)

    def section_data(self, index):
        s = self.get_section(index)
        start, size = s["sh_offset"], s["sh_size"]
        if start + size > len(self.data):
            raise ValueError("truncated section")
        return self.data[start:start + size]

    def symbols(self):
        for i, table in self.sections():
            if not isinstance(table, SymbolTableSection):
                continue
            if (table["sh_entsize"] != self.structs.Elf_Sym.sizeof()
                    or table["sh_offset"] + table["sh_size"] > len(self.data)):
                raise ValueError("invalid symbol table")
            strings = self.section_data(table["sh_link"])
            for slot, sym in enumerate(table.iter_symbols()):
                # Preserve arbitrary name bytes for linker anchors and alias ordering.
                pos = sym["st_name"]
                yield Symbol(i, slot, strings[pos:strings.index(0, pos)], sym["st_value"],
                             sym["st_size"], sym["st_info"]["type"], sym["st_info"]["bind"],
                             sym["st_shndx"])

    def functions(self):
        """Defined functions in address order, retaining aliases and zero sizes."""
        return sorted((s for s in self.symbols() if s.type == "STT_FUNC"
                       and isinstance(s.section, int)), key=lambda s: s.value)

    def named_functions(self):
        """Include GNU version suffixes in display names, leaving raw names intact."""
        versions = self.get_section_by_name(".gnu.version")
        definitions = self.get_section_by_name(".gnu.version_d")
        names = {v["vd_ndx"]: next(aux).name for v, aux in definitions.iter_versions()} if definitions else {}
        for sym in self.functions():
            name = sym.name
            if versions and sym.table == versions["sh_link"]:
                index = versions.get_symbol(sym.slot)["ndx"]
                if isinstance(index, int) and index & 0x7fff in names:
                    name += ("@" if index & 0x8000 else "@@") + names[index & 0x7fff]
            if name:
                yield sym, name

    def relocations(self, target=None):
        """sh_info identifies the target section, or zero for dynamic relocations."""
        for section in self.iter_sections():
            if not isinstance(section, RelocationSection):
                continue
            if target is not None and section["sh_info"] != target:
                continue
            table = self.get_section(section["sh_link"])
            for rel in section.iter_relocations():
                sym = table.get_symbol(rel["r_info_sym"])
                yield Relocation(rel["r_offset"], sym.name, sym["st_value"], rel["r_info_type"],
                                 rel["r_addend"] if rel.is_RELA() else None, section["sh_info"])
