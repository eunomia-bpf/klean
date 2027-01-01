"""Join unique extracted occurrences to audited executable-window receipts."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "solver/isa"))
import discharge
import linked


def objects(elf):
    found = defaultdict(list)
    for line in subprocess.check_output(["readelf", "-Ws", elf], text=True).splitlines():
        fields = line.split(maxsplit=7)
        if len(fields) == 8 and fields[6].isdigit():
            found[fields[7]].append(fields)
    return {name: int(row[1], 16) for name, rows in found.items() if len(rows) == 1
            for row in rows if row[3] == "OBJECT" and int(row[2], 0) == 8}


def bodies(elf, functions):
    """Use disassembly only to propose cuts and operands, never as a decoder proof."""
    names = defaultdict(list)
    for span, aliases in linked.inventory(elf).items():
        for name in aliases & functions:
            names[name].append(span)
    counts = Counter(pc for spans in names.values() for pc, _ in spans)
    targets = {pc: (name, size) for name, spans in names.items() if len(spans) == 1
               for pc, size in spans if counts[pc] == 1}
    with subprocess.Popen(["objdump", "-dw", elf], stdout=subprocess.PIPE, text=True) as proc:
        end = 0
        for line in proc.stdout:
            cols = line.split("\t")
            if len(cols) < 3 or not cols[0].endswith(":"):
                continue
            pc = int(cols[0][:-1], 16)
            if pc in targets:
                name, size = targets[pc]
                end, next_pc, body = pc + size, pc, []
            if pc >= end:
                continue
            raw = list(bytes.fromhex(cols[1]))
            if pc != next_pc or pc + len(raw) > end:
                end = 0
                continue
            body.append((pc, raw, " ".join(cols[2].split())))
            next_pc = pc + len(raw)
            if next_pc == end:
                yield name, body
        if proc.wait():
            raise ValueError("disassembly failed")


def counter(sites, body, symbols, globals_, row):
    """An entry pair with no intervening instructions, a zero branch and RET."""
    if (not row["local"] or row["status"] != "candidate" or
            row["contract"] != {"entry": [], "exit": []} or
            row["flow_actions"] != [[0, "ban:pinned"], [0, "acq:pinned"], [0, "rel:pinned"]]):
        return
    ops = [s for s in sites if s["kind"] in ("preemptInc", "preemptDec")]
    if len(ops) != 2 or len(body) < 5:
        return
    up, down = ops
    if (up["text"], down["text"]) != ("incq %gs:$0", "decq %gs:$0"):
        return
    if (any(s["callbr"] or s["successors"] for s in ops) or
            up["block"] != "entry" or down["block"] != "entry" or
            up["flags"] or up["result"] or down["flags"] != ["sideeffect"] or
            up["index"] >= down["index"] or up["signature"] != "void" or
            down["signature"] != "i8" or not down["result"] or
            up["constraints"] != "=*m,*m,~{dirflag},~{fpsr},~{flags}" or
            down["constraints"] != "=*m,={@cce},*m,~{memory},~{dirflag},~{fpsr},~{flags}" or
            len(up["operands"]) != 2 or up["operands"] != down["operands"] or
            up["operands"][0] != up["operands"][1]):
        return
    obj = re.fullmatch(r"ptr nonnull elementtype\(i64\) @(.+)", up["operands"][0])
    if not obj or globals_.get(obj[1]) != "preempt" or obj[1] not in symbols:
        return
    slot = symbols[obj[1]]
    pc = body[0][0]
    chunks = [bs for _, bs, _ in body[:5]]
    branch = re.fullmatch(r"je ([0-9a-f]+) .*", body[3][2])
    if (list(map(len, chunks)) != [4, 8, 8, 2, 1] or not branch or
            body[0][2] != "endbr64" or body[4][2] != "ret" or
            not all(text.startswith(op + " %gs:") and f"# {slot:x} " in text
                    for (_, _, text), op in zip(body[1:3], ("incq", "decq")))):
        return
    inc, dec, jump = [(v - pc - off) % (1 << 64) for v, off in
                      ((slot, 12), (slot, 20), (int(branch[1], 16), 22))]
    proof = (f"LinkedCounter.Closed {pc} {slot} {chunks} :=\n"
             f"  LinkedCounter.replay {inc} {dec} {jump}" + " (by decide +kernel)" * 4)
    return pc, chunks, proof, ops


def singles(sites, body, symbols):
    fences = [s for s in sites if s["text"] == ".byte 0xf, 0x1, 0xe8"]
    hits = [(pc, bs) for pc, bs, text in body if text == "serialize"]
    if (len(fences) == len(hits) == 1 and not fences[0]["callbr"] and
            not fences[0]["successors"]):
        site = fences[0]
        try:
            case = discharge.register_case(site, site["text"])
        except ValueError:
            case = None
        if case and case.op == ".serialize" and "memory" in site["clobbers"]:
            pc, bs = hits[0]
            yield pc, [bs], (f"LinkedInline.Serialized {pc} {bs} :=\n"
                             "  LinkedInline.serialize (by decide +kernel)"), fences
    # Require one inline site and one absolute segment load in the entire
    # function. Resolve symbolic displacements from the ELF object table.
    if len(sites) != 1:
        return
    site = sites[0]
    match = re.fullmatch(r"movq %(fs|gs):\$\{1:a\}, \$0", site["text"])
    if site["signature"] != "i64" or not site["result"] or site["callbr"] or site["successors"]:
        return
    if match:
        if (site["constraints"] != "=r,i,~{dirflag},~{fpsr},~{flags}" or
                len(site["operands"]) != 1 or site["flags"]):
            return
        sym = re.fullmatch(r"ptr nonnull @(.+)", site["operands"][0])
        if not sym or sym[1] not in symbols:
            return
        seg, slot = match[1], symbols[sym[1]]
    else:
        literal = re.fullmatch(r"movq? %(fs|gs):(-?[0-9]+),\s*\$0", site["text"])
        if not literal:
            return
        case = discharge.lower(site)
        if not isinstance(case, discharge.Case) or not case.exact_decode:
            return
        seg, slot = literal[1], int(literal[2]) % (1 << 64)
    hits = [(pc, bs, m[1]) for pc, bs, text in body
            if (m := re.fullmatch(rf"mov %{seg}:0x{slot:x},%(r[a-z0-9]+)", text))]
    if len(hits) == 1:
        pc, bs, reg = hits[0]
        args = f".{seg} .q {slot} .{reg}"
        yield pc, [bs], (f"LinkedInline.Issued {pc} {bs} (LinkedInline.loadReg {args} {len(bs)}) :=\n"
                         f"  LinkedInline.segment {args} (by decide +kernel) (by decide +kernel)"), sites


def site_key(site):
    return sha256(json.dumps(site, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def replay(work, elf, pack, verified):
    groups, records = defaultdict(list), defaultdict(list)
    with (work / "graph.jsonl").open() as graph:
        for row in map(json.loads, graph):
            records[row["name"]].append(row)
    with (work / "sites.jsonl").open() as raw:
        for site in map(json.loads, raw):
            groups[site["function"]].append(site)
    globals_ = tomllib.loads(pack.read_text()).get("asm_globals", {})
    symbols = objects(elf)
    proposals = {}
    for name, body in bodies(elf, set(groups)):
        sites = groups[name]
        if len(records[name]) != 1 or any(s["source"] != records[name][0]["unit"] or
                not s["triple"].startswith("x86_64-") for s in sites):
            continue
        pair = counter(sites, body, symbols, globals_, records[name][0])
        candidates = list(singles(sites, body, symbols))
        if pair and (sites[0]["source"], name) in verified:
            candidates.append(pair)
        for pc, chunks, proof, selected in candidates:
            if pc in proposals:
                raise ValueError("overlapping inline proposals")
            proposals[pc] = chunks, proof, selected
    spans = work / "inline-spans.txt"
    with spans.open("w") as out:
        for pc, (chunks, _, _) in sorted(proposals.items()):
            print(pc, *map(len, chunks), file=out)
    data = subprocess.check_output(["lake", "env", "lean", "--run", "solver/isa/Linked.lean",
                                    "--windows", elf, spans], cwd=ROOT, text=True)
    source = work / "InlineReplay.lean"
    rows, closed, functions = [], set(), set()
    with source.open("w") as out:
        print("import Solver.EndToEnd.LinkedCounter\nimport Solver.AxiomGate\nopen Solver.EndToEnd", file=out)
        for line in data.splitlines():
            pc, actual = json.loads(line)
            chunks, proof, selected = proposals.pop(pc)
            hashes = list(map(site_key, selected))
            if len(set(hashes) - closed) != len(hashes):
                raise ValueError("duplicate inline receipt")
            closed.update(hashes)
            if len(selected) == 2:
                functions.add((selected[0]["source"], selected[0]["function"]))
            if actual != chunks:
                raise ValueError("executable window mismatch")
            name = f"receipt_{len(rows)}"
            print(f"theorem {name} : {proof}", file=out)
            print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                  'throwError "inline audit failed"', file=out)
            rows.append(dict(pc=pc, theorem=name, chunks=chunks, sites=hashes))
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", source],
                   cwd=ROOT, check=True)
    receipts = work / "inline-linked.jsonl"
    receipts.write_text("".join(json.dumps(row) + "\n" for row in rows))
    report = dict(elf_sha256=linked.digest(elf), replay_sha256=linked.digest(source),
                  receipts_sha256=linked.digest(receipts), outside_executable=len(proposals),
                  functions=len(functions), sites=len(closed),
                  counter_property="GS word restored through RET on the selected CPU",
                  counter_entry=["live", "nonzero word", "increment does not wrap"],
                  instruction_scope="sequential retirement on immutable executable text")
    return report, closed, functions
