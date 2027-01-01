"""Require default symbol visibility on both sides of an ELF64 function import."""
from pathlib import Path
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


def symbol_offset(data, table, slot):
    for dynsym, kind, _link, entries in imports.sections(data):
        if kind == 11 and dynsym == table:
            return next(iter(entries)) + 24 * slot
    raise AssertionError(f"DYNSYM section {table} not found")


def matches(client_path, provider_path, row, seg, expected):
    client_data, provider_data = client_path.read_bytes(), provider_path.read_bytes()
    _, client_lines = load_map(client_data, client_path)
    _, provider_lines = load_map(provider_data, provider_path)
    fields = [row[k] for k in ("rela", "index", "site", "kind", "consumer_table",
                               "source", "provider_table", "target")]
    fields.extend([list(row["name"].encode()), row["pc"], row["size"]])
    lines = ["import Solver.Binary.Import", "import Solver.Certificate.LoadMap",
             "open Solver.Machine.Image Solver.Binary.Artifact Solver.Binary.Import",
             "noncomputable section", "set_option maxHeartbeats 4000000",
             "set_option maxRecDepth 8192",
             "namespace Client", *client_lines, "end Client",
             "namespace Provider", *provider_lines, "end Provider",
             f"def row0 : Row := ⟨{', '.join(map(str, fields))}⟩",
             f"example : matchesEntry Client.binary Provider.binary Provider.seg{seg} row0"
             f" = {'true' if expected else 'false'} := by decide +kernel"]
    code = "\n".join(lines) + "\n"
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                   input=code, text=True, cwd=ROOT, check=True)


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
    client_data, provider_data = client.read_bytes(), provider.read_bytes()
    loads, _ = load_map(provider_data, provider)
    span = locate(loads, row["pc"], max(1, row["size"]))
    assert span, row
    client_sym = symbol_offset(client_data, row["consumer_table"], row["source"])
    provider_sym = symbol_offset(provider_data, row["provider_table"], row["target"])
    assert client_data[client_sym + 5] == 0 and provider_data[provider_sym + 5] == 0
    matches(client, provider, row, span[0], True)
    for side, pos in (("client", client_sym), ("provider", provider_sym)):
        for visibility, tag in ((2, "hidden"), (3, "protected")):
            mutated = bytearray(client_data if side == "client" else provider_data)
            mutated[pos + 5] = visibility
            client_path = work / f"client_{side}_{tag}.elf"
            provider_path = work / f"provider_{side}_{tag}.elf"
            client_path.write_bytes(mutated if side == "client" else client_data)
            provider_path.write_bytes(mutated if side == "provider" else provider_data)
            matches(client_path, provider_path, row, span[0], False)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
