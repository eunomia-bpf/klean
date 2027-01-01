"""Reject ELF64 relocation section links in offline import replay."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import imports
from pointers import load_map, locate

CLIENT = """
extern int left(void);
int call_left(void) { return left(); }
"""

PROVIDER = "int left(void) { return 1; }"


def section_count(data):
    off, = struct.unpack_from("<Q", data, 40)
    stride, count = struct.unpack_from("<HH", data, 58)
    assert off and stride >= 64 and count
    return off, stride, count


def rela_link_offset(data, row):
    for rela, kind, _table, entries in imports.sections(data):
        if kind == 4 and rela == row["rela"]:
            off, stride, count = section_count(data)
            assert off + rela * stride + 44 <= len(data)
            return off + rela * stride + 40
    raise AssertionError(f"RELA section {row['rela']} not found")


def proof_for(mutated_client, mutated_path, client_path, provider_path, row, seg):
    _, client_lines = load_map(client_path.read_bytes(), client_path)
    _, mutated_lines = load_map(mutated_client, mutated_path)
    _, provider_lines = load_map(provider_path.read_bytes(), provider_path)
    fields = [row[k] for k in ("rela", "index", "site", "kind", "consumer_table",
                               "source", "provider_table", "target")]
    fields.extend([list(row["name"].encode()), row["pc"], row["size"]])
    lines = ["import Solver.Binary.Import", "import Solver.Certificate.LoadMap",
             "open Solver.Machine.Image Solver.Binary.Artifact Solver.Binary.Import",
             "noncomputable section", "set_option maxHeartbeats 4000000",
             "set_option maxRecDepth 8192",
             "namespace Client", *client_lines, "end Client",
             "namespace Mutated", *mutated_lines, "end Mutated",
             "namespace Provider", *provider_lines, "end Provider",
             f"def row0 : Row := ⟨{', '.join(map(str, fields))}⟩",
             f"example : matchesEntry Client.binary Provider.binary Provider.seg{seg} row0 = true := by decide +kernel",
             f"example : matchesEntry Mutated.binary Provider.binary Provider.seg{seg} row0 = false := by decide +kernel"]
    return "\n".join(lines) + "\n"


def check(work):
    client_src, client = work / "client.c", work / "client"
    provider = work / "functions.so"
    client_src.write_text(CLIENT)
    subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-nostdlib", "-shared",
                    "-x", "c", "-", "-o", provider], check=True, text=True,
                   input=PROVIDER)
    subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-ffreestanding", "-nostdlib",
                    "-no-pie", "-Wl,-e,call_left", "-Wl,--no-as-needed", client_src, provider,
                    "-o", client], check=True)
    rows = list(imports.proposals(client.read_bytes(), provider.read_bytes()))
    assert [r["name"] for r in rows] == ["left"], rows
    row = rows[0]
    loads, _ = load_map(provider.read_bytes(), provider)
    span = locate(loads, row["pc"], max(1, row["size"]))
    assert span, row
    data = client.read_bytes()
    pos = rela_link_offset(data, row)
    assert struct.unpack_from("<I", data, pos)[0] == row["consumer_table"]
    _, _, count = section_count(data)
    other = next(i for i in range(count) if i != row["consumer_table"])
    for label, link in (("zero", 0), ("other", other)):
        mutated = bytearray(data)
        mutated[pos:pos + 4] = struct.pack("<I", link)
        path = work / f"mutated_{label}.elf"
        path.write_bytes(mutated)
        code = proof_for(bytes(mutated), path, client, provider, row, span[0])
        subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                       input=code, text=True, cwd=ROOT, check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
