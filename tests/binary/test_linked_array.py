"""Exercise ordered pointer replay and rejection on a freestanding x86-64 ELF."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import linked_array as arrays

SOURCE = """
extern int left(void), right(void);
int first(void) { return left(); }
int second(void) { return right(); }
int (*const choices[])(void) = {first, first, second};
int dispatch(unsigned i) { return i < 3 ? choices[i]() : 0; }
"""


def check(work):
    src, image = work / "table.c", work / "table"
    src.write_text(SOURCE)
    cc = ["clang", "-target", "x86_64-linux-gnu", "-ffreestanding", "-O2", src]
    subprocess.run([*cc, "-S", "-emit-llvm", "-o", work / "table.ll"], check=True)
    provider = work / "functions.so"
    subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-nostdlib", "-shared",
                    "-x", "c", "-", "-o", provider], check=True, text=True,
                   input="int left(void) { return 1; } int right(void) { return 2; }")
    subprocess.run([*cc, "-nostdlib", "-no-pie", "-Wl,-e,dispatch", provider, "-o", image],
                   check=True)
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
    proof = "import Solver.Certificate.LinkedArrayReloc\n" + proof
    # Exactly adjacent spans are legal. Moving one byte inward must reject.
    start, end = obj["addr"], obj["addr"] + obj["size"]
    for site, ok in [(start - 8, True), (start - 7, False), (start + 8, False),
                     (end - 1, False), (end, True), (2**64 - 8, True), (2**64 - 7, False)]:
        proof += f"example : separate arrayObject {site} = {str(ok).lower()} := by decide +kernel\n"
    proof += "example : separate { arrayObject with addr := 2^64 - 1 } 0 = false := by decide +kernel\n"
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, cwd=ROOT, check=True)
    table, imports = arrays.replay_with_imports(image, work, "choices", provider, work, ["left", "right"])
    assert table["destinations"] == targets
    assert table["preservation"]["tiers"]["ClosedForProperty"] == 3
    assert table["preservation"]["relocation_count"] == len(imports["entries"]) == 2
    assert table["code_fetch"]["tiers"]["ClosedForProperty"] == 3
    assert table["code_fetch"]["relocation_count"] == 2
    assert table["distinct_addresses"] == 2
    assert imports["installation"]["tiers"] == imports["tiers"]
    assert imports["installation"]["tiers"]["ClosedForProperty"] == 2
    assert imports["installation"]["theorem"] == "Solver.Certificate.LinkedArray.installed"

    code = (work / "imports.proof").read_text() + "\nopen Client Solver.Certificate.LinkedArray\n"
    # Admission checks are independent of the data and code footprint tests.
    for a, b, ok in [(0, 8, True), (8, 0, True), (0, 0, False), (0, 7, False),
                     (7, 0, False), (0, 2**64 - 8, True), (0, 2**64 - 7, False)]:
        code += (f"example : checkSlots [{{ row0 with site := {a} }}, {{ row1 with site := {b} }}] "
                 f"= {str(ok).lower()} := by decide +kernel\n")
    code += "example : checkSlots [{ row0 with site := 2^64 - 7 }] = false := by decide +kernel\n"
    # Check the actual qword values independently, with the first site written last.
    bias = 0x100000
    for i, row in enumerate(imports["entries"]):
        code += (f"example : (install {{}} {bias} [row1, row0]).readSize .q {row['site']} "
                 f"= {bias + row['pc']} := by decide +kernel\n")
        code += (f"example (m : X86.Mem) : (install m {bias} [row1, row0]).readSize .q {row['site']} "
                 f"= {bias + row['pc']} := (installedSlots.2 m {bias} [row1, row0] "
                 f"(List.Perm.swap _ _ []) row{i} (by simp [bindings])).2\n")

    # Modify the last write to touch only the final, distinct destination.
    # The table itself is still separate, so the load check alone would pass.
    text = mapping(targets[-1])
    dst = arrays.literal(targets[-1])
    start = targets[-1]["addr"]
    end = start + targets[-1]["size"]
    for site, ok in [(start - 8, True), (start - 7, False), (end - 1, False), (end, True)]:
        code += f"example : separate arrayObject {site} = true := by decide +kernel\n"
        code += (f"example : checkCode {text} [{dst}] [row0, {{ row1 with site := {site} }}] "
                 f"= {str(ok).lower()} := by decide +kernel\n")
    code += (f"example : checkCode {text} destinations [row0, {{ row1 with site := {end - 1} }}] "
             "= false := by decide +kernel\n")
    code += (f"example : checkCode {{ {text} with len := {end - 1} - {text}.base }} "
             f"[{dst}] bindings = false := by decide +kernel\n")
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                   input=code, text=True, cwd=ROOT, check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
