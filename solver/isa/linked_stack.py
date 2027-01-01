"""Pair complete return graphs with checked symbolic SSA call closures."""
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path
import sqlite3
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def pair(report, addresses, sources, paths):
    import cache
    import scc_summary as scc

    # Keep every direct dependency. Ambiguous names, indirect calls and
    # missing definitions cannot be resolved by this projection.
    roots = {}
    for row in report["entries"]:
        frame = row.get("frame")
        if not frame or frame["syscall_cut"] or "ssa" in row:
            continue
        names = [n for n in row["symbols"] if n in sources]
        if len(names) == 1 and len(addresses[names[0]]) == 1:
            roots[names[0]] = row
    needed, units = set(), set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name in needed or len(sources.get(name, ())) != 1:
            continue
        (unit, fn), = sources[name]
        needed.add(name)
        units.add(unit)
        pending.extend(ins.get("callee") for _, _, ins in scc.extract.instructions(fn)
                       if ins["op"] == "call" and not ins.get("indirect"))

    rows = [r for unit in sorted(units) for r in scc.scan(unit, paths[unit], set(), {})
            if r["name"] in needed]
    definitions = {}
    for i, row in enumerate(rows):
        body = row.pop("body")
        if body and not any(site["indirect"] for site in row["sites"]):
            definitions[i] = body[0]
    graph = scc.resolve(rows, {}, set())
    with closing(sqlite3.connect(":memory:")) as db:
        db.execute("CREATE TABLE summaries (id TEXT PRIMARY KEY, effects TEXT NOT NULL)")
        components, _ = scc.infer(rows, graph, scc.VERSION, db)
    indices = scc.read_only_plan(rows, components, definitions)
    pairs = [(i, roots[rows[i]["name"]]) for i in indices if rows[i]["name"] in roots]
    report["frame"]["paired"] = len(pairs)
    if not pairs:
        return

    code = [cache.AUDIT_IMPORT, "import Solver.Certificate.LinkedStackPair",
            scc.render(rows), "open Klean.Llvm"]
    code += [f"namespace Input{i}\n{definitions[i]}\nend Input{i}" for i in indices]
    code.append(scc.render_property(rows, indices, []))
    for j, (i, row) in enumerate(pairs):
        frame = row["frame"]
        nodes = ", ".join(f"({r['pc']}, {r['offset']}, {r['saved']}, {list(bytes.fromhex(r['text']))})"
                          for r in frame["graph"])
        code.append(f"theorem cert_{j} : Solver.Certificate.LinkedStack.Paired ReplayReadOnly.program "
                    f"{i} {json.dumps(rows[i]['name'])} {row['address']} {report['load_bias']} "
                    f"(Solver.Certificate.LinkedStack.graphOf [{nodes}]) {frame['peak']} := "
                    "Solver.Certificate.LinkedStack.paired ReplayReadOnly.closed (by decide +kernel)")
    code.append(cache.AUDIT.format(len(pairs)))
    subprocess.run(["lake", "env", "lean", "-j2", "--stdin"], cwd=ROOT, input="\n".join(code),
                   text=True, check=True, stdout=sys.stderr)
    # Retain the exact symbolic program and its edges by digest. Graph
    # indices refer only to this invocation's emitted SSA image.
    image = {i: dict(unit=rows[i]["unit"], name=rows[i]["name"],
                     sha256=sha256(definitions[i].encode()).hexdigest(), imports=graph[i])
             for i in indices}
    report["frame"]["ssa_image"] = image
    for i, row in pairs:
        row["frame"]["ssa"] = dict(image[i], index=i, theorem="Solver.Certificate.LinkedStack.paired")
