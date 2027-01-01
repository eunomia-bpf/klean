"""Reject unsupported pointer array initializers and ELF symbol tables offline."""
from hashlib import sha256
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import linked_array as arrays

VALID = """
@choices = constant [3 x ptr] [ptr @first, ptr @first, ptr @second], align 8
define ptr @first() { ret ptr null }
define ptr @second() { ret ptr null }
"""


def rejects(ir, name, fragment):
    try:
        arrays.initializer(ir, name)
    except ValueError as error:
        assert fragment in str(error), error
    else:
        raise AssertionError(f"accepted {fragment}: {ir}")


ORDERED = VALID.replace("[ptr @first, ptr @first, ptr @second]",
                        "[ptr @first, ptr @second, ptr @first]")


def check(work):
    (work / "valid.ll").write_text(VALID)
    digest, names = arrays.initializer(work, "choices")
    assert len(digest) == 64 and all(c in "0123456789abcdef" for c in digest)
    assert digest == sha256(VALID.encode()).hexdigest(), digest
    assert names == ["first", "first", "second"], names
    rejects(work, "absent", "one immutable definition")

    # A repeated target keeps its exact position in the declared order.
    ordered = work / "ordered"
    ordered.mkdir()
    (ordered / "a.ll").write_text(ORDERED)
    digest, names = arrays.initializer(ordered, "choices")
    assert digest == sha256(ORDERED.encode()).hexdigest(), digest
    assert names == ["first", "second", "first"], names

    # Two immutable definitions of one name in separate translation units,
    # whether they agree on targets or only on the target set.
    ambiguous = work / "ambiguous"
    ambiguous.mkdir()
    (ambiguous / "a.ll").write_text(VALID)
    (ambiguous / "b.ll").write_text(VALID)
    rejects(ambiguous, "choices", "one immutable definition")
    (ambiguous / "b.ll").write_text(VALID.replace("second", "third"))
    rejects(ambiguous, "choices", "one immutable definition")
    (ambiguous / "b.ll").write_text(ORDERED)
    rejects(ambiguous, "choices", "one immutable definition")

    # A mutable array has no immutable initializer.
    mutable = work / "mutable"
    mutable.mkdir()
    (mutable / "a.ll").write_text(VALID.replace("constant", "global"))
    rejects(mutable, "choices", "one immutable definition")

    # A mutable definition in another unit competes with an immutable one.
    competing = work / "competing"
    competing.mkdir()
    (competing / "a.ll").write_text(VALID)
    (competing / "b.ll").write_text(VALID.replace("constant", "global"))
    rejects(competing, "choices", "one immutable definition")

    # An interposable constant is not bound by one immutable definition.
    weak = work / "weak"
    weak.mkdir()
    (weak / "a.ll").write_text(VALID.replace("constant", "weak constant"))
    rejects(weak, "choices", "one immutable definition")

    # A null entry leaves one slot without a pointer.
    missing = work / "missing"
    missing.mkdir()
    (missing / "a.ll").write_text(VALID.replace("[ptr @first, ptr @first, ptr @second]",
                                               "[ptr @first, ptr null, ptr @second]"))
    rejects(missing, "choices", "incomplete pointer array")

    # The declared length exceeds the initialized entries.
    short = work / "short"
    short.mkdir()
    (short / "a.ll").write_text(VALID.replace("[3 x ptr]", "[4 x ptr]"))
    rejects(short, "choices", "incomplete pointer array")

    # A scalar constant is not an array initializer.
    scalar = work / "scalar"
    scalar.mkdir()
    (scalar / "a.ll").write_text(VALID.replace("[3 x ptr] [ptr @first, ptr @first, ptr @second]",
                                               "ptr @second"))
    rejects(scalar, "choices", "incomplete pointer array")


SHT_SYMTAB = 2
STT_OBJECT, STT_FUNC = 1, 2
WANTED = {"choices": STT_OBJECT, "first": STT_FUNC, "second": STT_FUNC}
SHNDX = 5


def symtab(entries):
    """Build a SYMTAB payload and its string table from (name, kind, idx, addr, size)."""
    names = bytearray(b"\0")
    data = bytearray()
    for name, kind, idx, addr, size in entries:
        pos = len(names) if name else 0
        if name:
            names += name.encode() + b"\0"
        data += struct.pack("<IBBHQQ", pos, (1 << 4) | kind, 0, idx, addr, size)
    return bytes(data), bytes(names)


class SyntheticElf:
    """Just the section view consumed by linked_array.symbols."""

    def __init__(self, entries):
        payload, strings = symtab(entries)
        nul = b""
        # name, type, flags, addr, offset, size, link, info, align, entsize
        self.sections = [
            (0, 3, 0, 0, 0, len(nul), 0, 0, 1, 0),              # .strtab filler
            (0, SHT_SYMTAB, 0, 0, 0, len(payload), 2, 1, 8, 24),
            (0, 3, 0, 0, 0, len(strings), 0, 0, 1, 0),            # .strtab
        ]
        self._data = {0: nul, 1: payload, 2: strings}

    def section(self, index):
        return self._data[index]


VALID_ENTRIES = [
    ("", 0, 0, 0, 0),
    ("choices", STT_OBJECT, SHNDX, 0x402000, 24),
    ("first", STT_FUNC, SHNDX, 0x401000, 12),
    ("second", STT_FUNC, SHNDX, 0x401020, 20),
]


def rejects_symbols(entries, fragment):
    try:
        arrays.symbols(SyntheticElf(entries), WANTED)
    except ValueError as error:
        assert fragment in str(error), error
    else:
        raise AssertionError(f"accepted {fragment}")


def check_symbols():
    # Valid table keeps the exact table, index, address and extent of each name.
    got = arrays.symbols(SyntheticElf(VALID_ENTRIES), WANTED)
    assert set(got) == set(WANTED), got
    for name, index in [("choices", 1), ("first", 2), ("second", 3)]:
        row = got[name]
        expected = VALID_ENTRIES[index]
        assert row == dict(name=name, table=1, index=index,
                           addr=expected[3], size=expected[4]), row

    # Duplicate defined names reject, whether the extents differ or agree.
    rejects_symbols(VALID_ENTRIES + [("first", STT_FUNC, SHNDX, 0x401040, 8)], "first")
    rejects_symbols(VALID_ENTRIES + [VALID_ENTRIES[2]], "first")

    # A defined entry of the wrong kind rejects.
    wrong = [VALID_ENTRIES[0], VALID_ENTRIES[1],
             ("first", STT_OBJECT, SHNDX, 0x401000, 12), VALID_ENTRIES[3]]
    rejects_symbols(wrong, "first")

    # A missing name rejects with the remaining name listed.
    rejects_symbols([VALID_ENTRIES[0], VALID_ENTRIES[1], VALID_ENTRIES[2]], "second")

    # Undefined and zero-sized entries do not satisfy a wanted symbol.
    undefined = [VALID_ENTRIES[0], VALID_ENTRIES[1], VALID_ENTRIES[2],
                 ("second", STT_FUNC, 0, 0, 20)]
    rejects_symbols(undefined, "second")
    zero = [VALID_ENTRIES[0], VALID_ENTRIES[1], VALID_ENTRIES[2],
            ("second", STT_FUNC, SHNDX, 0x401020, 0)]
    rejects_symbols(zero, "second")


class NoElf:
    def __init__(self, *args, **kwargs):
        raise AssertionError("initializer opened the ELF image")


def no_tool(*args, **kwargs):
    raise AssertionError("initializer ran an external tool")


def run(work):
    original_run, original_elf = arrays.subprocess.run, arrays.Elf
    arrays.subprocess.run, arrays.Elf = no_tool, NoElf
    try:
        check(work)
        check_symbols()
    finally:
        arrays.subprocess.run, arrays.Elf = original_run, original_elf


if __name__ == "__main__":
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp).resolve())
