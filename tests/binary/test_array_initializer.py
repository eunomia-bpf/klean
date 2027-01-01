"""Reject unsupported pointer array initializers and keep valid order."""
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


def check(work):
    (work / "valid.ll").write_text(VALID)
    digest, names = arrays.initializer(work, "choices")
    assert len(digest) == 64 and all(c in "0123456789abcdef" for c in digest)
    assert names == ["first", "first", "second"], names
    rejects(work, "absent", "one immutable definition")

    # Two immutable definitions of one name in separate translation units.
    ambiguous = work / "ambiguous"
    ambiguous.mkdir()
    (ambiguous / "a.ll").write_text(VALID)
    (ambiguous / "b.ll").write_text(VALID)
    rejects(ambiguous, "choices", "one immutable definition")
    (ambiguous / "b.ll").write_text(VALID.replace("second", "third"))
    rejects(ambiguous, "choices", "one immutable definition")

    # A mutable array has no immutable initializer.
    mutable = work / "mutable"
    mutable.mkdir()
    (mutable / "a.ll").write_text(VALID.replace("constant", "global"))
    rejects(mutable, "choices", "one immutable definition")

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


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
