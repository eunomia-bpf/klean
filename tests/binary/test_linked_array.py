"""Exercise ordered pointer replay and rejection on a freestanding x86-64 ELF."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import linked_array as arrays

SOURCE = """
int first(void) { return 1; }
int second(void) { return 2; }
int (*const choices[])(void) = {first, first, second};
int dispatch(unsigned i) { return i < 3 ? choices[i]() : 0; }
"""


def check(work):
    src, image = work / "table.c", work / "table"
    src.write_text(SOURCE)
    cc = ["clang", "-target", "x86_64-linux-gnu", "-ffreestanding", "-O2", src]
    subprocess.run([*cc, "-S", "-emit-llvm", "-o", work / "table.ll"], check=True)
    subprocess.run([*cc, "-nostdlib", "-no-pie", "-Wl,-e,dispatch", "-o", image], check=True)
    _, names = arrays.initializer(work, "choices")
    assert names == ["first", "first", "second"]
    elf = arrays.Elf(image)
    obj, targets, proof = arrays.proposal(elf, "choices", names)
    loads, _ = arrays.pointers.header(elf.data, image)

    def mapping(sym):
        index, _, _ = arrays.pointers.locate(loads, sym["addr"], sym["size"])
        return f"seg{index}"

    inspect = f"Solver.Certificate.LinkedArray.inspect binary {mapping(obj)} {mapping(targets[0])}"
    # Preserve the target set while changing the order, count or a symbol name.
    for invalid in (targets[::-1], targets[1:], [dict(targets[0], name="second"), *targets[1:]]):
        values = ", ".join(map(arrays.literal, invalid))
        proof += f"example : {inspect} arrayObject [{values}] = false := by decide +kernel\n"
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, cwd=ROOT, check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
