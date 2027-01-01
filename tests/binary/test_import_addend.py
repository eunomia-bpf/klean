"""Exercise rejection of nonzero ELF64 function relocation addends in import replay."""
from pathlib import Path
import json
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import imports

SOURCE = "extern int left(void);\nint entry(void) { return left(); }\n"
PROVIDER = "int left(void) { return 1; }\n"


def check(work):
    src = work / "client.c"
    src.write_text(SOURCE)
    provider = work / "provider.so"
    subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-nostdlib", "-shared",
                    "-x", "c", "-", "-o", provider], check=True, text=True, input=PROVIDER)
    image = work / "client"
    subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-ffreestanding", "-O2",
                    "-nostdlib", "-no-pie", "-Wl,-e,entry", src, provider, "-o", image],
                   check=True)

    raw = image.read_bytes()
    rows = list(imports.proposals(raw, provider.read_bytes()))
    assert len(rows) == 1, rows
    row = rows[0]
    receipt = imports.replay(image, provider, work, [row["name"]])
    assert receipt["entries"] == rows
    assert receipt["tiers"]["ClosedForProperty"] == 1

    proof = (work / "imports.proof").read_text()
    seg = proof.split("Provider.binary Provider.", 1)[1].split(" row0", 1)[0]
    assert seg.startswith("seg"), seg

    rela = next(r for i, kind, _, r in imports.sections(raw) if i == row["rela"])
    assert rela.step == 24
    addend = rela.start + 24 * row["index"] + 16
    assert raw[addend:addend + 8] == bytes(8)

    addends = [("plus1", 1), ("plus8", 8), ("plus_top", 2**63),
               ("minus1", 2**64 - 1), ("minus8", 2**64 - 8)]
    checks = ["open Solver.Machine.Image Solver.Binary.Artifact Solver.Binary.Import",
              f"example : matchesEntry Client.binary Provider.binary Provider.{seg} row0 "
              "= true := by decide +kernel"]
    for name, value in addends:
        mutated = bytearray(raw)
        struct.pack_into("<Q", mutated, addend, value)
        changed = [i for i, (a, b) in enumerate(zip(raw, mutated)) if a != b]
        assert changed and all(addend <= i < addend + 8 for i in changed)
        path = work / f"client_{name}"
        path.write_bytes(bytes(mutated))
        checks.append(f"namespace Bad_{name}\n"
                      f"def binary : File := load_map% {json.dumps(str(path))}\n"
                      f"end Bad_{name}")
        checks.append(f"example : matchesEntry Bad_{name}.binary Provider.binary Provider.{seg} "
                      "row0 = false := by decide +kernel")
    code = proof + "\n" + "\n".join(checks) + "\n"
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                   input=code, text=True, cwd=ROOT, check=True)
    assert provider.read_bytes() and image.read_bytes() == raw


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
