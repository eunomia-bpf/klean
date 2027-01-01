"""Rejection and ordering for linked_array.initializer on hand-written IR."""
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import linked_array as arrays


def write_units(work, units):
    for name, text in units.items():
        (work / name).write_text(text, encoding="utf-8")


def rejected(work, name, *units):
    write_units(work, dict(units))
    try:
        arrays.initializer(work, name)
    except ValueError:
        return
    raise AssertionError(f"expected ValueError for {name} in {units!r}")


def check(work):
    # Complete array with repeated destinations keeps exact declaration order.
    write_units(work, {
        "a.ll": "@choices = constant [3 x ptr] [ptr @first, ptr @first, ptr @second]\n",
    })
    digest, names = arrays.initializer(work, "choices")
    assert len(digest) == 64 and all(c in "0123456789abcdef" for c in digest)
    assert names == ["first", "first", "second"], names

    # Multiple immutable definitions in separate translation units are
    # ambiguous, even when their bodies agree.
    rejected(work, "choices",
             ("a.ll", "@choices = constant [2 x ptr] [ptr @first, ptr @second]\n"),
             ("b.ll", "@choices = constant [2 x ptr] [ptr @first, ptr @second]\n"))

    # A mutable array is not an immutable definition.
    rejected(work, "choices",
             ("a.ll", "@choices = global [2 x ptr] [ptr @first, ptr @second]\n"))

    # A missing (null) slot leaves the array incomplete.
    rejected(work, "choices",
             ("a.ll", "@choices = constant [3 x ptr] [ptr @first, null, ptr @second]\n"))

    # A truncated initializer does not cover every declared element.
    rejected(work, "choices",
             ("a.ll", "@choices = constant [3 x ptr] [ptr @first, ptr @second]\n"))

    # No definition at all is rejected.
    rejected(work, "absent",
             ("a.ll", "@choices = constant [1 x ptr] [ptr @first]\n"))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
    print("test_array_initializer: ok")
