"""Reject nonzero RELA addends on function imports while keeping the receipt."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import imports
import pointers

SOURCE = """
extern int left(void), right(void);
int entry(void) { return left() + right(); }
"""

ADDENDS = [1, 0x1000, 2**64 - 8, 2**64 - 1]


def rela_offset(data, row):
    shoff, = struct.unpack_from("<Q", data, 40)
    stride, = struct.unpack_from("<H", data, 58)
    start, = struct.unpack_from("<Q", data, shoff + row["rela"] * stride + 24)
    return start + row["index"] * 24


def patched(client, offset, addend):
    raw = bytearray(client)
    struct.pack_into("<Q", raw, offset + 16, addend)
    return bytes(raw)


def check(work):
    src, image = work / "import.c", work / "import"
    src.write_text(SOURCE)
    cc = ["clang", "-target", "x86_64-linux-gnu", "-ffreestanding", "-O2", src]
    provider = work / "functions.so"
    subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-nostdlib", "-shared",
                    "-x", "c", "-", "-o", provider], check=True, text=True,
                   input="int left(void) { return 1; } int right(void) { return 2; }")
    subprocess.run([*cc, "-nostdlib", "-no-pie", "-Wl,-e,entry", provider, "-o", image],
                   check=True)
    client_bytes, provider_bytes = image.read_bytes(), provider.read_bytes()
    rows = list(imports.proposals(client_bytes, provider_bytes))
    assert {r["name"] for r in rows} == {"left", "right"}
    code = imports.certificate(image, provider, rows)
    provider_loads, _ = pointers.load_map(provider_bytes, provider)

    # Each positive control keeps the receipt with the zero addend. Mutating
    # only the eight addend bytes of one RELA entry must reject its row, even
    # though proposal filtering would have discarded the mutated entry.
    for i, row in enumerate(rows):
        offset = rela_offset(client_bytes, row)
        assert struct.unpack_from("<Q", client_bytes, offset + 16) == (0,)
        span = pointers.locate(provider_loads, row["pc"], max(1, row["size"]))
        assert span is not None and span[2] & 1
        seg = span[0]
        code += f"\nexample : Solver.Binary.Import.matchesEntry Client.binary " \
                f"Provider.binary Provider.seg{seg} row{i} = true := by decide +kernel\n"
        for addend in ADDENDS:
            raw = patched(client_bytes, offset, addend)
            assert len(raw) == len(client_bytes)
            path = work / f"patched_{i}_{addend}.bin"
            path.write_bytes(raw)
            _, lines = pointers.load_map(raw, path)
            code += f"\nnamespace Patched{i}_{addend}\n" + "\n".join(lines) + \
                    f"\nend Patched{i}_{addend}\n"
            code += f"example : Solver.Binary.Import.matchesEntry Patched{i}_{addend}.binary " \
                    f"Provider.binary Provider.seg{seg} row{i} = false := by decide +kernel\n"

    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                   input=code, text=True, cwd=ROOT, check=True)
    assert image.read_bytes() == client_bytes and provider.read_bytes() == provider_bytes


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
