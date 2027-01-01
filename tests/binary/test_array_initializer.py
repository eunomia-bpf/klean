"""Reject unsupported pointer array initializers and keep valid order."""
from hashlib import sha256
from pathlib import Path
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
    finally:
        arrays.subprocess.run, arrays.Elf = original_run, original_elf


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp).resolve())
