"""Replay inline reads and segment updates at instruction entry in a linked ELF."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import groupby
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "solver/isa"))
import discharge
import linked
import linked_array
import translated
import instructions
from extract import lean_site


def read_family(site):
    """Register allocation is recovered from the linked instruction in Lean."""
    if (not site["triple"].startswith("x86_64-") or site["callbr"] or site["successors"]
            or not site["result"]):
        return None
    cc = ["dirflag", "fpsr", "flags"]
    tail = ",~{dirflag},~{fpsr},~{flags}"
    args = site["operands"]
    text = site["text"]
    if re.fullmatch(r"[ \t]*btq[ \t]+\$2,[ \t]*\$1[ \t]*", text):
        if (site["flags"] == ["sideeffect"] and site["signature"] == "i8"
                and site["constraints"] == "={@ccc},*m,Ir,~{memory}" + tail
                and site["clobbers"] == ["memory", *cc] and len(args) == 2
                and args[0].startswith("ptr ") and args[1].startswith("i64 ")):
            return "bt", "q"
        return None
    if site["flags"] or site["clobbers"] != cc:
        return None
    ty = site["signature"]
    if text == "lea 0(%rip), $0" and not args and ty == "i64" and site["constraints"] == "=r" + tail:
        return "lea", "q"
    match = re.fullmatch(r"(bsr|bsf|tzcnt|lzcnt|popcnt)([wlq]?) \$1,(\$0|\$\{0:q\})", text)
    if not match or not args:
        return None
    op, suffix, dst = match.groups()
    width = suffix or {"i16": "w", "i32": "l", "i64": "q"}.get(ty)
    if not width or not args[0].startswith(f"i{discharge.SIZES[width]} "):
        return None
    narrow = width == "q" and ty == "i32"
    if (ty != f"i{discharge.SIZES[width]}" and not narrow) or dst != ("${0:q}" if narrow else "$0"):
        return None
    if len(args) == 1 and not narrow and site["constraints"] == "=r,r" + tail:
        return op, width
    if (suffix and len(args) == 2 and args[1].startswith(ty + " ")
            and site["constraints"] == "=r,r,0" + tail):
        return op, width


def candidates(work):
    """Group by machine operands within one unambiguous source definition."""
    extract = json.loads((work / "extract.json").read_text())
    units = defaultdict(list)
    for key in extract["function_hashes"]:
        name, source = key.split("@", 1)
        units[unquote(name)].append(source)
    groups = defaultdict(list)
    with (work / "sites.jsonl").open() as raw, (work / "asm-index.jsonl").open() as index:
        for line, mapped in zip(raw, index, strict=True):
            site, row = json.loads(line), json.loads(mapped)
            if any(row[k] != site[k] for k in ("source", "function", "block", "index")):
                raise ValueError("assembly identity mismatch")
            name = site["function"]
            family = discharge.segment_family(site) or read_family(site)
            if family and units[name] == [site["source"]] and instructions.direct(site, row):
                groups[name, family].append((site, row["site_sha256"]))
    for key, group in groups.items():
        # Reject inconsistent extraction and mixed contracts. Block order
        # and SSA numbering have no relationship to linked address order.
        sites = [s for s, _ in group]
        if len({(s["block"], s["index"]) for s in sites}) != len(group):
            continue
        results = [s["result"] for s in sites if s["result"]]
        if len(set(results)) != len(results):
            continue
        # A register or pointer input may have a different SSA name at
        # each occurrence. The theorem covers every key at every PC.
        reads = isinstance(key[1], tuple)
        if all(s == dict(sites[0], block=s["block"], index=s["index"], result=s["result"],
                         operands=s["operands"] if reads else sites[0]["operands"])
               for s in sites):
            yield key, group


def registers():
    for names in ("al ax eax rax", "bl bx ebx rbx", "cl cx ecx rcx", "dl dx edx rdx",
                  "sil si esi rsi", "dil di edi rdi", "bpl bp ebp rbp"):
        for suffix, name in zip("bwlq", names.split()):
            yield name, (suffix, names.split()[-1])
    for i in range(8, 16):
        for suffix, extension in zip("bwlq", ("b", "w", "d", "")):
            yield f"r{i}{extension}", (suffix, f"r{i}")


def instructions_by_operand(path):
    """Disassembly proposes allocations. Lean reconstructs the full instruction."""
    regs = dict(registers())
    hits = defaultdict(list)
    pattern = re.compile(r"(mov|inc[wlq]|dec[wlq])\s+%(fs|gs):(-?0x[0-9a-f]+)(\(%rip\))?(?:,%(\w+))?")
    scan = re.compile(r"(bsr|bsf|tzcnt|lzcnt|popcnt)\s+%(\w+),%(\w+)")
    bt = re.compile(r"bt\s+%(\w+),[^%]*\(.*\)")
    lea = re.compile(r"lea\s+0x0\(%rip\),%(\w+)")
    with subprocess.Popen(["objdump", "-dw", path], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            parts = line.split("\t")
            if len(parts) < 3 or not parts[0].endswith(":"):
                continue
            text = parts[2].partition("#")[0].strip()
            if m := scan.fullmatch(text):
                op, src, dst = m.groups()
                if src in regs and dst in regs and regs[src][0] == regs[dst][0]:
                    hits[op, regs[dst][0]].append((int(parts[0][:-1], 16), list(bytes.fromhex(parts[1]))))
                continue
            if (m := bt.fullmatch(text)) or (m := lea.fullmatch(text)):
                if m[1] in regs and regs[m[1]][0] == "q":
                    hits[text.split()[0], "q"].append((int(parts[0][:-1], 16), list(bytes.fromhex(parts[1]))))
                continue
            match = pattern.fullmatch(text)
            if not match:
                continue
            op, seg, disp, relative, dst = match.groups()
            if op == "mov":
                if dst not in regs:
                    continue
                suffix, dst = regs[dst]
            else:
                op, suffix = op[:-1], op[-1]
            pc, raw = int(parts[0][:-1], 16), list(bytes.fromhex(parts[1]))
            addr = (int(disp, 16) + (pc + len(raw) if relative else 0)) % (1 << 64)
            hits[op, suffix, seg, addr].append((pc, raw, dst, bool(relative)))
        if proc.wait():
            raise ValueError("disassembly failed")
    return hits


def proposals(elf, selected):
    wanted = {name: 2 for name, _ in selected}
    wanted.update({family.symbol: 1 for _, family in selected if isinstance(family, discharge.SegmentFamily)})
    symbols = linked_array.symbols(elf, wanted, strict=False)
    hits = instructions_by_operand(elf.path)
    for (name, family), group in selected.items():
        fn = symbols.get(name)
        if not fn:
            continue
        if isinstance(family, tuple):
            start = fn["addr"]
            matches = [(pc, raw) for pc, raw in hits[family]
                       if start <= pc and pc + len(raw) <= start + fn["size"]]
            if len(matches) == len(group) and len({pc for pc, _ in matches}) == len(group):
                for (pc, raw), (site, digest) in zip(matches, group, strict=True):
                    yield dict(site_sha256=digest, pc=pc, function=fn, instruction=family[0],
                               width=discharge.SIZES[family[1]], bytes=raw, multiplicity=len(group),
                               block=site["block"], index=site["index"]), [s for s, _ in group]
            continue
        obj = symbols.get(family.symbol)
        bits = discharge.SIZES[family.suffix]
        if not obj or obj["size"] * 8 != bits:
            continue
        start = fn["addr"]
        pool = hits[family.op, family.suffix, family.segment, obj["addr"]]
        matches = [(pc, raw, dst, rel) for pc, raw, dst, rel in pool
                   if start <= pc and pc + len(raw) <= start + fn["size"]]
        if len(matches) != len(group) or len({m[0] for m in matches}) != len(matches):
            continue
        if "${1:a}" in group[0][0]["text"] and any(m[3] for m in matches):
            continue
        # Zip only chooses a receipt ordering. Each theorem covers all keys.
        keys = [s for s, _ in group]
        for (pc, raw, dst, rel), (site, digest) in zip(matches, group, strict=True):
            yield dict(site_sha256=digest, pc=pc, function=fn, operand=obj, segment=family.segment,
                       instruction=family.op, width=bits, register=dst, relative=rel, bytes=raw,
                       multiplicity=len(keys), block=site["block"], index=site["index"]), keys


def key_literal(site):
    fields = lean_site({k: v for k, v in site.items() if k not in ("source", "function")})
    return f"⟨{json.dumps(site['source'])}, {json.dumps(site['function'])}, {fields}⟩"


def literal(row, keys):
    if "operand" not in row:
        return f"⟨{keys}, {linked_array.literal(row['function'])}, ⟨{row['pc']}, {row['bytes']}⟩⟩"
    family = ".mov ." + row["register"] if row["instruction"] == "mov" else "." + row["instruction"]
    size = {8: "b", 16: "w", 32: "d", 64: "q"}[row["width"]]
    return (f"⟨{keys}, {linked_array.literal(row['function'])}, {linked_array.literal(row['operand'])}, "
            f"{json.dumps(row['operand']['name'])}, .{row['segment']}, .{size}, {family}, "
            f"{str(row['relative']).lower()}, ⟨{row['pc']}, {row['bytes']}⟩⟩")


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
    closed = set()
    with proof.open("w") as out:
        print("import ElfData\nimport Solver.EndToEnd.AsmReadOnly\nimport Solver.AxiomGate",
              "open Solver.EndToEnd.LinkedInline", "set_option maxHeartbeats 4000000",
              "set_option maxRecDepth 8192", sep="\n", file=out)
        batches = defaultdict(list)
        for sites, group in groupby(proposed, key=lambda pair: pair[1]):
            items = list(group)
            mapped = [(row, translated.executable(segments, row["pc"], len(row["bytes"])))
                      for row, _ in items]
            if any(j is None or counts[row["pc"]] != 1 for row, j in mapped):
                continue
            name = f"sites{len(rows)}"
            print(f"def {name} : List EnvSpec.Asm.Key := [",
                  ",\n".join(map(key_literal, sites)), "]", sep="\n", file=out)
            for (row, j), site in zip(mapped, sites, strict=True):
                slot = len(rows)
                ns = "" if "operand" in row else "Solver.EndToEnd.LinkedReadTemplate."
                print(f"def binding{slot} : {ns}Binding := {literal(row, name)}", file=out)
                batches[j, ns].append(slot)
                rows.append(row)
                closed.add(json.dumps(site, sort_keys=True))
        for (j, ns), slots in batches.items():
            for offset in range(0, len(slots), 32):
                batch = slots[offset:offset+32]
                name = f"batch{batch[0]}"
                members = ", ".join(f"binding{i}" for i in batch)
                print(f"def {name} : List {ns}Binding := [{members}]",
                      f"theorem {name}Ok : ∀ x ∈ {name}, {ns}Closed binary ⟨{header[0]}, virt⟩ x :=",
                      f"  {ns}replayAll virtParsed virt{j}Valid virt{j}Mem (by decide +kernel)",
                      f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name}Ok do "
                      'throwError "inline audit failed"', sep="\n", file=out)
                for i in batch:
                    rows[i].update(theorem=name + "Ok", binding=f"binding{i}")
    translated.check_proof(work, proof)
    if len(closed) != len(rows) or binary.read_bytes() != elf.data:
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
