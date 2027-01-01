"""Replay unique inline segment loads at instruction entry in a linked ELF."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "solver/isa"))
import linked
import linked_array
import translated
import instructions
from extract import lean_site


def candidates(work):
    """Exclude duplicate definitions, including those with no inline sites."""
    extract = json.loads((work / "extract.json").read_text())
    units = defaultdict(list)
    for key in extract["function_hashes"]:
        name, source = key.split("@", 1)
        units[unquote(name)].append(source)
    groups = defaultdict(list)
    with (work / "sites.jsonl").open() as raw, (work / "asm-index.jsonl").open() as index:
        for line, mapped in zip(raw, index, strict=True):
            site, row = json.loads(line), json.loads(mapped)
            key = sha256(json.dumps(site, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
            if key != row["site_sha256"]:
                raise ValueError("assembly mapping mismatch")
            if site["text"].strip():
                groups[site["function"]].append((site, row))
    for name, group in groups.items():
        if len(group) != 1:
            continue
        site, row = group[0]
        match = re.fullmatch(r"movq %(fs|gs):\$\{1:a\}, \$0", site["text"])
        if (not match or units[name] != [site["source"]] or not site["triple"].startswith("x86_64-")
                or site["kind"] != "unknown" or site["callbr"] or site["successors"] or not site["result"]
                or site["signature"] != "i64" or site["flags"] or len(site["operands"]) != 1
                or site["constraints"] != "=r,i,~{dirflag},~{fpsr},~{flags}"):
            continue
        obj = re.fullmatch(r"ptr nonnull @([a-zA-Z_.$][\w.$]*)", site["operands"][0])
        if obj and instructions.direct(site, row):
            yield name, (site, row["site_sha256"], match[1], obj[1])


def loads(path):
    """Disassembly proposes addresses and destinations. Lean rechecks both."""
    hits = defaultdict(list)
    with subprocess.Popen(["objdump", "-dw", path], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            parts = line.split("\t")
            if len(parts) < 3 or not parts[0].endswith(":"):
                continue
            match = re.fullmatch(r"mov\s+%(fs|gs):0x([0-9a-f]+),%(r[a-z0-9]+)", parts[2].strip())
            if match:
                hits[match[1], int(match[2], 16)].append(
                    (int(parts[0][:-1], 16), list(bytes.fromhex(parts[1])), match[3]))
        if proc.wait():
            raise ValueError("disassembly failed")
    return hits


def proposals(elf, selected):
    ranges = defaultdict(list)
    for span, names in linked.inventory(elf.path).items():
        for name in names & selected.keys():
            ranges[name].append(span)
    wanted = {name: 2 for name, spans in ranges.items() if len(spans) == 1}
    wanted.update({selected[name][3]: 1 for name in wanted})
    symbols = linked_array.symbols(elf, wanted)
    hits = loads(elf.path)
    for name, (site, key, seg, operand) in selected.items():
        if name not in symbols:
            continue
        fn, obj = symbols[name], symbols[operand]
        start = fn["addr"]
        matches = [(pc, raw, reg) for pc, raw, reg in hits[seg, obj["addr"]]
                   if start <= pc and pc + len(raw) <= start + fn["size"]]
        if len(matches) == 1 and obj["size"] == 8:
            pc, raw, reg = matches[0]
            yield dict(site_sha256=key, pc=pc, function=fn, operand=obj, segment=seg,
                       register=reg, bytes=raw), site


def literal(row, site):
    fields = lean_site({k: v for k, v in site.items() if k not in ("source", "function")})
    key = f"⟨{json.dumps(site['source'])}, {json.dumps(site['function'])}, {fields}⟩"
    return (f"⟨{key}, {linked_array.literal(row['function'])}, {linked_array.literal(row['operand'])}, "
            f"{json.dumps(row['operand']['name'])}, .{row['segment']}, .{row['register']}, "
            f"⟨{row['pc']}, {row['bytes']}⟩⟩")


def replay(work, binary):
    elf = linked_array.Elf(binary)
    if elf.kind != 2:
        raise ValueError("expected an x86-64 executable")
    layout = translated.layout(elf.data)
    if layout is None:
        raise ValueError("unsupported ELF load map")
    header, segments, _ = layout
    proposed = list(proposals(elf, dict(candidates(work))))
    counts = Counter(row["pc"] for row, _ in proposed)
    image = translated.compile_image(binary, work, header, segments)
    proof = work / "InlineReplay.lean"
    rows = []
    with proof.open("w") as out:
        print("import ElfData\nimport Solver.EndToEnd.LinkedInline\nimport Solver.AxiomGate",
              "open Solver.EndToEnd.LinkedInline", "set_option maxHeartbeats 4000000",
              "set_option maxRecDepth 8192", sep="\n", file=out)
        for row, site in proposed:
            pc = row["pc"]
            j = translated.executable(segments, pc, len(row["bytes"]))
            if j is None or counts[pc] != 1:
                continue
            name = f"load{len(rows)}"
            print(f"def {name} : Load := {literal(row, site)}",
                  f"theorem {name}Ok : Closed binary ⟨{header[0]}, virt⟩ {name} :=",
                  f"  replay virtParsed virt{j}Valid virt{j}Mem (by decide +kernel)",
                  f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name}Ok do "
                  'throwError "inline audit failed"', sep="\n", file=out)
            rows.append(dict(row, theorem=name + "Ok"))
    translated.check_proof(work, proof)
    closed = {row["site_sha256"] for row in rows}
    if len(closed) != len(rows) or linked.digest(binary) != sha256(elf.data).hexdigest():
        raise ValueError("duplicate site or changed executable")
    receipts = work / "inline-linked.jsonl"
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    return dict(elf_sha256=sha256(elf.data).hexdigest(), image_sha256=linked.digest(image),
                replay_sha256=linked.digest(proof), receipts_sha256=linked.digest(receipts),
                sites=len(rows)), closed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    import sweep

    work, binary = args.work.resolve(), args.binary.resolve()
    groups, units = sweep.partition((binary.parent / "source").resolve(), binary.parent,
                                    ROOT / "usecases/linux/packs/sweep.toml")
    extract = json.loads((work / "extract.json").read_text())
    asm = json.loads((work / "asm.json").read_text())
    assembly = sweep.ledger(work, extract, asm, units, None, binary)
    report = dict(assembly=assembly, scopes=sweep.scoped_tiers(groups, extract))
    sweep.check_partitions(report)
    sweep.check_locked(report, extract)
    (work / "inline-summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(assembly["tiers"]))
