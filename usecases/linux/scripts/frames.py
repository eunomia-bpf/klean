"""Replay resource preservation across a build's source-qualified call graph."""
from collections import Counter, defaultdict
import fcntl
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "solver/flow"))
import cache as flow_cache
import summary as flow_summary


def candidates(rows, calls, sites, unsupported=()):
    """Remove open bodies, then their callers. Recursion needs no depth limit."""
    public = defaultdict(list)
    for key, row in rows.items():
        if not row["local"]:
            public[row["name"]].append(key)
    expected = Counter((c["source"], c["caller"], c["callee"]) for c in calls)
    actual = Counter()
    targets, parents = {}, defaultdict(set)
    blocked = set(unsupported)
    for key, row in rows.items():
        unit, name = key
        targets[key] = []
        if (row["status"] != "inactive" or row["flow_actions"]
                or row.get("conditional_edges") or sites[key]):
            blocked.add(key)
        for edge in row["calls"]:
            dest = edge["callee"]
            actual[unit, name, dest] += edge["count"]
            local = (unit, dest)
            choices = [local] if rows.get(local, {}).get("local") else public.get(dest, [])
            if dest is None or len(choices) != 1:
                blocked.add(key)
                continue
            target, = choices
            if edge["kind"] != "direct" or edge["targets"] != [target[0]]:
                raise ValueError("inconsistent direct call resolution")
            targets[key].append(target)
            parents[target].add(key)
    if actual != expected or not sites.keys() <= rows.keys():
        raise ValueError("call or assembly inventory mismatch")
    pending = list(blocked)
    while pending:
        for parent in parents.pop(pending.pop(), ()):
            if parent not in blocked:
                blocked.add(parent)
                pending.append(parent)
    return {k: v for k, v in targets.items() if k not in blocked}


def configurations(work, build, pack, selected):
    """Reconstruct the actual blocks, transfers and returns from the frozen input."""
    rules = flow_summary.load_pack(pack)
    units = {unit for unit, _ in selected}
    for unit, path in flow_cache.inputs(work / "ir", build):
        if unit not in units:
            continue
        for fn in flow_summary.extract.iter_functions(path.read_text()):
            key = unit, fn["name"]
            if key not in selected:
                continue
            actions, interface = flow_summary.project(fn, rules, set())
            if interface is not None or any(action != "ret" for _, action in actions):
                raise ValueError("frame contains a declared effect")
            status, proof = flow_summary.obligation(fn, (actions, [[], []]))
            if status == "candidate":
                yield key, proof[0]


def replay(work, build, pack, extract, lock):
    graph = work / "graph.jsonl"
    stream = work / "sites.jsonl"
    with graph.open() as f:
        rows = {(r["unit"], r["name"]): r for r in map(json.loads, f)}
    with stream.open() as f:
        sites = Counter((s["source"], s["function"]) for s in map(json.loads, f))
    selected = candidates(rows, extract["calls"], sites)
    cfgs = dict(configurations(work, build, pack, selected))
    if cfgs.keys() != selected.keys():
        # An unsupported transfer invalidates the transitive callers as well.
        selected = candidates(rows, extract["calls"], sites, selected.keys() - cfgs.keys())
    ids = {k: i for i, k in enumerate(selected)}
    manifest = work / "frames.jsonl"
    bodies, definitions = [], []
    with manifest.open("w") as out:
        for key, targets in selected.items():
            row = rows[key]
            edges = [ids[t] for t in targets]
            debt = sites[key] + sum(e["count"] for e in row["calls"] if e["kind"] != "direct")
            cfg = flow_summary.flow.lean_cfg(str(ids[key]), cfgs[key])
            definitions.append(cfg)
            print(json.dumps(dict(id=ids[key], unit=key[0], name=key[1], ir_hash=row["ir_hash"],
                                  calls=edges, open_effects=debt)), file=out)
            bodies.append(f"Body.mk cfg_{ids[key]} {debt} {edges}")
    code = ("import Solver.EndToEnd.CallFrame\nopen Solver.EndToEnd.CallFrame Klean.Flow\n"
            "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
            + "\n".join(definitions) + "\ndef bodies : Graph := [" + ",\n".join(bodies) + "]\n"
            f"theorem cert_0 : check bodies {len(ids)} = true := by decide +kernel\n"
            f"theorem cert_1 : Balanced bodies {len(ids)} := balanced cert_0\n")
    with lock.open("a") as guard:
        fcntl.flock(guard, fcntl.LOCK_EX)
        flow_cache.run_lean(code, 2, flow_cache.MEMORY_MIB)
    return set(ids), dict(functions=len(ids), callers=sum(bool(v) for v in selected.values()),
                          edges=sum(map(len, selected.values())),
                          theorem="Solver.EndToEnd.CallFrame.balanced", residual=["binaryBinding"],
                          manifest_sha256=sha256(manifest.read_bytes()).hexdigest(),
                          replay_sha256=sha256(code.encode()).hexdigest())
