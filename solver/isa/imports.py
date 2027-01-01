"""Replay ELF64 function relocations against a shared object's dynamic symbols."""
from hashlib import sha256
from pathlib import Path
from struct import unpack_from
import subprocess

if __package__:
    from .pointers import ROOT, load_map, locate
else:
    from pointers import ROOT, load_map, locate


def sections(data):
    off, = unpack_from("<Q", data, 40)
    stride, count = unpack_from("<HH", data, 58)
    if not off or stride < 64 or not count or off + count * stride > len(data):
        raise ValueError("expected ordinary ELF64 section headers")
    for i in range(count):
        kind, _, _, start, size, link, _, _, width = unpack_from("<I4QII2Q", data, off + i*stride + 4)
        if kind in (4, 11):  # SHT_RELA, SHT_DYNSYM
            if width != 24 or size % width or start + size > len(data):
                raise ValueError("invalid ELF64 table")
            yield i, kind, link, range(start, start + size, width)


def functions(data, imported):
    sh, = unpack_from("<Q", data, 40)
    stride, count = unpack_from("<HH", data, 58)
    for table, kind, link, entries in sections(data):
        if kind != 11:
            continue
        if link >= count:
            raise ValueError("invalid string table link")
        start, size = unpack_from("<QQ", data, sh + stride*link + 24)
        if start + size > len(data):
            raise ValueError("truncated string table")
        for slot, pos in enumerate(entries):
            offset, info, _, index, pc, extent = unpack_from("<IBBHQQ", data, pos)
            if info & 15 != 2 or (index == 0) != imported:
                continue
            end = data.index(b"\0", start + offset, start + size)
            yield table, slot, data[start+offset:end].decode(), pc, extent


def proposals(client, provider):
    definitions = {}
    for table, slot, name, pc, size in functions(provider, False):
        if name in definitions:
            raise ValueError(f"ambiguous dynamic definition: {name}")
        definitions[name] = (table, slot, pc, size)
    imports = {(table, slot): name for table, slot, name, _, _ in functions(client, True)}
    for rela, kind, table, entries in sections(client):
        if kind != 4:
            continue
        for index, pos in enumerate(entries):
            site, tag, source = unpack_from("<QII", client, pos)
            name = imports.get((table, source))
            if name is None:
                continue
            if name not in definitions:
                raise ValueError(f"missing dynamic definition: {name}")
            export, target, pc, size = definitions[name]
            yield dict(rela=rela, index=index, site=site, kind=tag, consumer_table=table,
                       source=source, provider_table=export, target=target, name=name,
                       pc=pc, size=size)


def certificate(client, provider, rows):
    slots, consumer = load_map(client.read_bytes(), client.resolve())
    loads, library = load_map(provider.read_bytes(), provider.resolve())
    lines = ["import Solver.Binary.Import", "import Solver.Certificate.LoadMap",
             "import Solver.AxiomGate",
             "open Solver.Machine.Image Solver.Binary.Artifact Solver.Binary.Import",
             "noncomputable section", "set_option maxHeartbeats 4000000",
             "set_option maxRecDepth 8192", "namespace Client", *consumer, "end Client",
             "namespace Provider", *library, "end Provider"]
    for i, row in enumerate(rows):
        slot = locate(slots, row["site"], 8)
        if not slot or not slot[2] & 2:
            raise ValueError(f"relocation outside writable mapping: {row['name']}")
        span = locate(loads, row["pc"], max(1, row["size"]))
        if not span or not span[2] & 1:
            raise ValueError(f"definition outside executable mapping: {row['name']}")
        seg = span[0]
        # Only numeric literals enter a row, including the exact symbol bytes.
        fields = [row[k] for k in ("rela", "index", "site", "kind", "consumer_table",
                                   "source", "provider_table", "target")]
        fields.extend([list(row["name"].encode()), row["pc"], row["size"]])
        lines.extend([
            f"def row{i} : Row := ⟨{', '.join(map(str, fields))}⟩",
            f"theorem match{i} : Receipt Client.binary Provider.binary Provider.seg{seg} row{i} :=",
            f"  receipt Client.parsed Client.mem{slot[0]} (by decide +kernel)",
            f"    Provider.parsed Provider.ok{seg} Provider.mem{seg}",
            "    (by decide +kernel) (by decide +kernel)",
            f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``match{i} do "
            'throwError "import audit failed"'])
    return "\n".join(lines) + "\n"


def replay(client: Path, provider: Path, work: Path, expected, *, extend=None):
    before = [p.read_bytes() for p in (client, provider)]
    rows = list(proposals(*before))
    if not rows or {r["name"] for r in rows} != set(expected):
        raise ValueError("relocations do not cover the function import inventory")
    proof = work / "imports.proof"
    code = certificate(client, provider, rows)
    if extend is not None:
        preamble, extra = extend(before[0], rows)
        code = preamble + code + extra
    proof.write_text(code)
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                   input=code, cwd=ROOT, check=True, text=True)
    if proof.read_text() != code or before != [p.read_bytes() for p in (client, provider)]:
        raise ValueError("import replay inputs changed")
    return dict(unit="function relocation matched to a file-backed executable definition",
                client_sha256=sha256(before[0]).hexdigest(),
                provider_sha256=sha256(before[1]).hexdigest(),
                tiers=dict(Extracted=len(rows), LocallyCertified=len(rows),
                           ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows)),
                entries=rows)
