"""Replay register observations at system entry, return or direct tail transfer."""
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def unique_pairs(rows, addresses, sources):
    """One named SSA definition and one entry address, with no competing alias."""
    for row in rows:
        names = [name for name in row["symbols"] if name in sources]
        if len(names) != 1:
            continue
        name, = names
        if len(addresses[name]) == len(sources[name]) == 1:
            yield row, name, sources[name][0]


def emit_definition(fn, extract):
    stream = StringIO()
    extract.emit_lean_fn(stream, fn)
    return stream.getvalue().partition("\ndef asmSites_")[0]


def proposal(fn, value, extract, addresses, bias):
    """Select an unambiguous entry statement. Lean checks its position and input."""
    number = value["value"]
    if value["kind"] == "tail":
        for block, index, ins in extract.instructions(fn):
            if block != "entry" or ins["op"] in ("call_asm", "extram"):
                return
            if ins["op"] == "call":
                callee = ins.get("callee")
                targets = addresses.get(callee, [])
                if (ins.get("indirect") or not callee or callee.startswith("llvm.")
                        or len(targets) != 1 or targets[0]["address"] + bias != number):
                    return
                return dict(index=index, callee=callee)
        return
    if value["kind"] == "syscall":
        sites = [s for s in extract.asm_sites(fn)
                 if s["block"] == "entry" and s["text"] == "syscall"]
        if len(sites) != 1:
            return
        site, = sites
        if (site["callbr"] or not site["triple"].startswith("x86_64-")
                or "sideeffect" not in site["flags"] or site["signature"] != "i64"):
            return
        return site
    if len(fn["blocks"]) != 1 or not fn["ret"].startswith("i") or not fn["ret"][1:].isdigit():
        return
    width = int(fn["ret"][1:])
    label, stmts = fn["blocks"][0]
    if label != "entry" or len(stmts) != 1 or stmts[0]["op"] != "ret" or not 0 < width <= 64:
        return
    literal = stmts[0].get("v") or ""
    if literal.removeprefix("-").isdecimal() and (int(literal) - number) % (1 << width) == 0:
        return {}


def pair(report, addresses, sources):
    import cache
    import discharge
    from summary import extract

    def candidates():
        for row, name, (unit, fn) in unique_pairs(report["entries"], addresses, sources):
            value = row.get("boundary")
            if not value:
                continue
            site = proposal(fn, value, extract, addresses, report["load_bias"])
            if site is None:
                continue
            slot = None
            if value["kind"] == "syscall":
                try:
                    discharge.syscall_case(site)
                    slot = discharge.syscall_number(site)
                except discharge.Unsupported:
                    # Preserve the weaker first-input observation for layouts
                    # outside the fixed-register subset. It proves no binding.
                    if not site["constraints"].startswith(("={ax},{ax},", "={ax},0,")):
                        continue
                index = 0 if slot is None else slot
                if site["operands"][index:index + 1] != [f"i64 {value['value']}"]:
                    continue
            definition = emit_definition(fn, extract)
            if extract.UNSUPPORTED in definition:
                continue
            kind = "Number" if slot is not None else kinds[value["kind"]]
            yield row, unit, name, definition, site, kind, slot

    kinds = {"syscall": "Entry", "ret": "Return", "tail": "Tail"}
    counts = dict.fromkeys(kinds, 0)
    for batch in cache.shards(candidates(), 48):
        code = ["import Solver.Certificate.LinkedOperand\nopen Klean.Llvm Solver.Certificate.LinkedValue\n"
                "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"]
        for i, (row, _, name, definition, site, kind, slot) in enumerate(batch):
            code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n")
            obs = row["boundary"]
            chunks = [list(bytes.fromhex(bs)) for bs in obs["chunks"]]
            pc, bias = row["address"], report["load_bias"]
            args = f"Input{i}.fn_{extract.lean_symbol(name)} {json.dumps(name)} "
            if kind == "Tail":
                args += f"{json.dumps(site['callee'])} {site['index']} {pc} {bias} {chunks} {obs['value'] - bias}"
            else:
                if obs["kind"] == "syscall":
                    args += extract.lean_site(site) + " "
                    if slot is not None:
                        args += f"{discharge.syscall_layout(discharge.syscall_shape(site))} {slot} "
                args += f"{pc} {bias} {chunks} {obs['value']}"
                if obs["kind"] == "syscall":
                    args += f" {pc + bias + sum(map(len, chunks))}"
            code.append(f"theorem cert_{i} : Paired{kind} {args} := paired{kind} (by decide +kernel)\n")
        audited = cache.AUDIT_IMPORT + "".join(code) + cache.AUDIT.format(len(batch))
        subprocess.run(["lake", "env", "lean", "-j1", f"-M{cache.MEMORY_MIB}", "--stdin"],
                       cwd=ROOT, text=True, input=audited, check=True, stdout=sys.stderr)
        for row, unit, name, definition, site, kind, slot in batch:
            value = row["boundary"]
            receipt = dict(unit=unit, name=name, sha256=sha256(definition.encode()).hexdigest(),
                           theorem="Solver.Certificate.LinkedValue.paired" + kind)
            if site:
                receipt["site"] = site
            if slot is not None:
                receipt["number_operand"] = slot
            value["ssa"] = receipt
            counts[value["kind"]] += 1
    report["boundary"]["paired"] = counts
