"""Reject unsupported pointer array initializers and keep valid order."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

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


def without_elf_tools(call):
    """Run an in-memory check while any subprocess would fail the test."""
    original = subprocess.run
    def forbidden(*args, **kwargs):
        raise AssertionError(f"initializer invoked {args}")
    subprocess.run = forbidden
    try:
        return call()
    finally:
        subprocess.run = original


def check(work):
    def unit(files, name="unit"):
        directory = work / name
        directory.mkdir()
        for filename, text in files.items():
            (directory / filename).write_text(text)
        return directory

    valid = unit({"valid.ll": VALID}, "valid")
    digest, names = arrays.initializer(valid, "choices")
    assert digest == sha256((valid / "valid.ll").read_bytes()).hexdigest(), digest
    assert names == ["first", "first", "second"], names

    # Repeated slots keep initializer order; they are not deduplicated or sorted.
    reversed_slots = unit({"reversed.ll": VALID.replace(
        "[ptr @first, ptr @first, ptr @second]",
        "[ptr @second, ptr @first, ptr @first]")}, "reversed")
    _, names = arrays.initializer(reversed_slots, "choices")
    assert names == ["second", "first", "first"], names

    # A repeated target in every slot still lists each index once, in order.
    all_first = unit({"all_first.ll": VALID.replace(
        "[ptr @first, ptr @first, ptr @second]",
        "[ptr @first, ptr @first, ptr @first]")}, "all_first")
    _, names = arrays.initializer(all_first, "choices")
    assert names == ["first", "first", "first"], names

    rejects(valid, "absent", "one immutable definition")

    # Two immutable definitions of one name in separate translation units.
    ambiguous = unit({"a.ll": VALID, "b.ll": VALID}, "ambiguous")
    rejects(ambiguous, "choices", "one immutable definition")
    (ambiguous / "b.ll").write_text(VALID.replace("second", "third"))
    rejects(ambiguous, "choices", "one immutable definition")

    # Both visible, and only one other file declaring the symbol externally.
    declared = unit({"a.ll": VALID,
                     "b.ll": "@choices = external constant [3 x ptr]\n"}, "declared")
    digest, names = arrays.initializer(declared, "choices")
    assert digest == sha256((declared / "a.ll").read_bytes()).hexdigest(), digest
    assert names == ["first", "first", "second"], names

    # A mutable array has no immutable initializer.
    mutable = unit({"a.ll": VALID.replace("constant", "global")}, "mutable")
    rejects(mutable, "choices", "one immutable definition")

    # A mutable definition competing with an immutable one in another unit.
    competing_mutable = unit({"a.ll": VALID,
                             "b.ll": VALID.replace("constant", "global")}, "competing_mutable")
    rejects(competing_mutable, "choices", "one immutable definition")

    # A null entry leaves one slot without a pointer.
    missing = unit({"a.ll": VALID.replace(
        "[ptr @first, ptr @first, ptr @second]",
        "[ptr @first, ptr null, ptr @second]")}, "missing")
    rejects(missing, "choices", "incomplete pointer array")

    # The declared length exceeds the initialized entries.
    short = unit({"a.ll": VALID.replace("[3 x ptr]", "[4 x ptr]")}, "short")
    rejects(short, "choices", "incomplete pointer array")

    # The declared length is trimmed, dropping a repeated target.
    trimmed = unit({"a.ll": VALID.replace("[3 x ptr]", "[2 x ptr]")}, "trimmed")
    _, names = arrays.initializer(trimmed, "choices")
    assert names == ["first", "first"], names

    # A scalar constant is not an array initializer.
    scalar = unit({"a.ll": VALID.replace(
        "[3 x ptr] [ptr @first, ptr @first, ptr @second]", "ptr @second")}, "scalar")
    rejects(scalar, "choices", "incomplete pointer array")

    # Only the LLVM text is consulted; no ELF tool runs on any path.
    without_elf_tools(lambda: arrays.initializer(valid, "choices"))
    without_elf_tools(lambda: rejects(ambiguous, "choices", "one immutable definition"))
    without_elf_tools(lambda: rejects(missing, "choices", "incomplete pointer array"))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
