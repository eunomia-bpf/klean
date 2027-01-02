"""Replay exact symbols, reject wrong argument and branch, and count functions once."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import tv


def test_unique_pairs():
    row = {"symbols": ["f", "alias"]}
    definition = ("one.ll", {"name": "f"})
    pairs = tv.linked_value.unique_pairs
    assert list(pairs([row], {"f": [1]}, {"f": [definition]})) == [(row, "f", definition)]
    assert not list(pairs([row], {"f": [1, 2]}, {"f": [definition]}))
    assert not list(pairs([row], {"f": [1]}, {"f": [definition, definition]}))
    assert not list(pairs([row], {"f": [1]}, {"f": [definition], "alias": [definition]}))


def test_translation():
    bodies = {
        "choose": "test %edi,%edi; je 1f; mov %edi,%eax; ret; 1: mov $7,%eax; ret",
        "flipped": "test %edi,%edi; jne 1f; mov %edi,%eax; ret; 1: mov $7,%eax; ret",
        "literal": "mov $7,%eax; ret",
        "wrong": "mov $8,%eax; ret",
        "unexpected_write": "mov %edi,(%rsi); mov $7,%eax; ret",
    }
    assembly = "".join(f".globl {name}\n.type {name},@function\n{name}: {body}\n"
                       f".size {name}, .-{name}\n" for name, body in bodies.items())
    branch = """  %cond = icmp eq i32 %x, 0
  br i1 %cond, label %yes, label %no
no:
  ret i32 %x
yes:
  ret i32 7"""
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        work = Path(tmp)
        image = work / "example"
        subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-nostdlib", "-no-pie",
                        "-Wl,-e,choose", "-x", "assembler", "-", "-o", image],
                       input=assembly, text=True, check=True)
        ir = ['target triple = "x86_64-linux-gnu"']
        for name in bodies:
            term = branch if name in ("choose", "flipped") else "  ret i32 7"
            ir.append(f"define i32 @{name}(i32 %x) {{\nentry:\n{term}\n}}")
        (work / "input.ll").write_text("\n".join(ir))
        rows = list(tv.validate(image, work, work))
        assert {r["name"] for r in rows} == {"choose", "literal"}
        assert {r["value"] for r in rows if r["name"] == "choose"} == {7, 1, 2**32-1}
        assert tv.report(rows) == dict(functions=2, constant_returns=1, sampled_only=1,
                                       receipts=4, multi_block=1)
        # A substituted symbol must fail the file-bound theorem even when
        # both ranges have valid instruction boundaries.
        elf = tv.Elf(image)
        inputs = list(tv.candidates(elf, work, tv.translated.layout(elf.data)[1]))
        literal = next(r for r in inputs if r["name"] == "literal")
        wrong = next(r for r in inputs if r["name"] == "wrong")
        try:
            list(tv.replay([(dict(literal, slot=wrong["slot"]), None, [], 7)], work))
        except RuntimeError as exc:
            assert "decide" in str(exc)
        else:
            raise AssertionError("accepted another symbol's slot")


if __name__ == "__main__":
    test_unique_pairs()
    test_translation()
