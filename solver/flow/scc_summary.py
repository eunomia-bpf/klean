"""Infer property-relative SCC summaries from a snapshot of Clang LLVM IR.

  klean-solve flow scc --work-dir ir --json graph.json --out-lean graph.lean

The kernel checks the projected graph. Implementation, dispatch, ownership
and excluded external effects remain binding obligations in Verified. The
report gives no linked-image credit. Cache entries are untrusted proposals
from previous successful replays. Every hit is checked again.
"""
import argparse
from collections import defaultdict
from contextlib import closing
import json
from pathlib import Path
import re
import sqlite3
import subprocess

import indirect_targets as indirect
import summary
from cache import fingerprint
from summary import digest, extract

ROOT = Path(__file__).resolve().parents[2]
VERSION = "callgraph-1"


def tarjan(graph):
    """Iterative DFS, returning components in callee-first order."""
    number, low, stack, active = {}, {}, [], set()
    for root in graph:
        if root in number:
            continue
        work = [(root, None)]
        while work:
            v, edges = work[-1]
            if edges is None:
                number[v] = low[v] = len(number)
                stack.append(v)
                active.add(v)
                edges = iter(graph[v])
                work[-1] = (v, edges)
            for w in edges:
                if w not in number:
                    work.append((w, None))
                    break
                if w in active:
                    low[v] = min(low[v], number[w])
            else:
                work.pop()
                if work:
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[v])
                if low[v] == number[v]:
                    component = []
                    while True:
                        w = stack.pop()
                        active.remove(w)
                        component.append(w)
                        if w == v:
                            break
                    yield sorted(component)


def signature(head, args):
    """Compare the scalar ABI subset including extension attributes and CC."""
    head = re.sub(r"^(?:(?:dso_local|internal|private|hidden|protected)\s+)*", "", head)
    cc = re.match(r"(fastcc|coldcc|ccc)\s+", head)
    sig = [cc[1] if cc else "ccc"]
    head = head[cc.end():] if cc else head
    items = [head] + (extract.split_top(args) if args.strip() else [])
    for i, item in enumerate(items):
        item = item.strip()
        if re.search(r"\b(?:sret|byval|byref|inreg|nest|swiftself|swifterror|inalloca|preallocated)\b", item):
            return None
        ty = extract.strip_attrs(item) if not i else extract.read_ty(item, 0)[0]
        if not re.fullmatch(r"void|i\d+|ptr|float|double", ty):
            return None
        sig.append([ty, re.findall(r"\b(?:signext|zeroext)\b", item)])
    return sig


def call_info(fn, attrs):
    """Retain the call-site ABI and memory restriction lost by SSA lowering.
    Reject alignment ambiguity and unsupported multiline signatures."""
    calls = []
    for line in fn["body"]:
        m = re.match(rf"\s*(?:%{extract.SYMBOL}\s*=\s*)?(?:musttail |notail |tail )?"
                     r"(?:call|invoke|callbr)\s+(.*)", line)
        if not m:
            continue
        body = m[1]
        target = next((x for x in extract.CALL_TARGET.finditer(body) if x[1]), None)
        if not target or " asm " in body[:target.start()]:
            continue
        end = extract.closing_paren(body, target.end())
        if end is None:
            return []
        sig = signature(body[:target.start()].strip(), body[target.end():end])
        suffix = body[end+1:].split(",", 1)[0].strip()
        tail = re.sub(extract.QUOTED, "", attrs.get(suffix, suffix))
        readonly = bool(re.search(r"(?:^| )memory\((?:read|none)\)(?: |$)", tail))
        calls.append((target[1], sig, readonly))
    return calls


def scan(unit, path, owned, rules):
    text = path.read_text()
    module = digest(text)
    layout = re.findall(r"^target (?:datalayout|triple) = .+$", text, re.M)
    tables = indirect.initializers(text, owned)
    attrs = dict(re.findall(r"^attributes (#\d+) = \{ (.*) \}$", text, re.M))
    for fn in extract.iter_functions(text):
        name = fn["name"]
        if not name:
            raise ValueError(f"unrecognized definition in {unit}")
        head, _, rest = fn["header"].partition("@" + name + "(")
        end = extract.closing_paren(rest, 0)
        abi = signature(head[7:].strip(), rest[:end]) if end is not None else None
        points = indirect.points_to(fn, tables)
        sites, direct = [], set()
        info = call_info(fn, attrs)
        if rules:
            try:
                actions, _ = summary.project(fn, rules, set())
                if any(a != "ret" for _, a in actions):
                    direct.add("resource")
            except ValueError:
                direct.add("resource")
        for b, (_, block) in enumerate(fn["blocks"]):
            for i, ins in enumerate(block):
                op = ins["op"]
                if op == "ret" and ins["v"] is not None:
                    direct.add("result")
                if op in ("store", "atomicrmw", "cmpxchg"):
                    direct.add("write")
                if op in ("extram", "va_arg") or "site" in ins:
                    direct.update(("result", "write", "resource"))
                if op not in ("call", "callbr", "invoke") or "site" in ins:
                    continue
                target = (points.get((b, i)) if ins["indirect"] else
                          indirect.Targets(frozenset([ins["callee"]])))
                sites.append(dict(block=b, index=i, operand=ins["operand"], indirect=ins["indirect"],
                                  args=ins["args"], target=target))
        if len(info) != len(sites) or any(s["operand"] != c[0] for s, c in zip(sites, info)):
            info = [(None, None, False)] * len(sites)
        for site, (_, sig, readonly) in zip(sites, info):
            site.update(signature=[layout, sig] if sig else None, readonly=readonly)
        yield dict(unit=unit, name=name, implementation=digest([unit, module, fn["header"]]),
                   local=bool(re.match(r"define (?:private|internal) ", head)),
                   abi=[layout, abi] if abi else None, direct=sorted(direct), sites=sites)


def resolve(rows, rules, frames):
    """Local linkage wins. A unique definition and matching ABI are necessary
    even for direct calls. Actual linkage remains in the binding premise."""
    public, local, abis = defaultdict(list), {}, {}
    for i, row in enumerate(rows):
        key = row["unit"], row["name"]
        if key in local:
            raise ValueError(f"duplicate definition: {key}")
        local[key] = i
        if not row["local"]:
            public[row["name"]].append(i)
        row["abi_id"] = abis.setdefault(digest(row["abi"]), len(abis))

    graph = {}
    unused = set(frames)
    for i, row in enumerate(rows):
        edges = set()
        for site in row["sites"]:
            proposal = site.pop("target")
            sig = site.pop("signature")
            resolved = {}
            if proposal and sig:
                for name in proposal.initial | proposal.updates:
                    idx = local.get((row["unit"], name))
                    if idx is None or not rows[idx]["local"]:
                        if len(public[name]) != 1:
                            break
                        idx = public[name][0]
                    if rows[idx]["abi"] != sig:
                        break
                    resolved[name] = idx
                else:
                    ids = sorted(set(resolved.values()))
                    site.update(targets=ids, abi=abis[digest(sig)],
                                initial=sorted(resolved[n] for n in proposal.initial),
                                updates=sorted(resolved[n] for n in proposal.updates))
                    edges.update(ids)
                    if any(("calls", n) in rules for n in resolved):
                        row["direct"] = sorted(set(row["direct"]) | {"resource"})
                    continue
            site["targets"] = []
            # Narrowing creates an ExternalsBound premise at this exact
            # implementation and instruction. No contract is discharged here.
            key = f'{row["implementation"]}:{site["block"]}:{site["index"]}'
            fallback = ["result"]
            for effect in ("write", "resource"):
                obligation = f"{key}:{effect}"
                if obligation in frames:
                    unused.discard(obligation)
                elif effect != "write" or not site["readonly"]:
                    fallback.append(effect)
            site["fallback"] = fallback
        graph[i] = sorted(edges)
    if unused:
        raise ValueError(f"unmatched external frame obligation: {min(unused)}")
    return graph


def infer(rows, graph, version, db):
    """All members share the union at the least fixpoint of a may analysis.
    Include the complete transitive dependency identity in each cache key."""
    components = []
    hits = 0
    for rank, members in enumerate(tarjan(graph)):
        inside = set(members)
        deps = sorted({rows[j]["rank"] for i in members for j in graph[i] if j not in inside})
        key = digest([version, [rows[i] for i in members], [components[d]["key"] for d in deps]])
        cached = db.execute("SELECT effects FROM summaries WHERE id=?", (key,)).fetchone()
        if cached:
            effects = json.loads(cached[0])
            hits += 1
        else:
            joined = set()
            for i in members:
                joined.update(rows[i]["direct"])
                for site in rows[i]["sites"]:
                    joined.update(site.get("fallback", []))
            for d in deps:
                joined.update(components[d]["effects"])
            effects = sorted(joined)
        for i in members:
            rows[i].update(rank=rank, effects=effects)
        components.append(dict(members=members, dependencies=deps, effects=effects, key=key,
                               recursive=len(members) > 1 or members[0] in graph[members[0]]))
    return components, hits


def render(rows):
    def effects(names):
        if not set(names) <= {"write", "resource", "result"}:
            raise ValueError("unknown cached effect")
        return "[" + ", ".join("." + name for name in names) + "]"

    def call(site):
        if not site["targets"]:
            flags = [str(e in site["fallback"]).lower() for e in ("write", "resource")]
            return ".unknown " + " ".join(flags)
        if not site["indirect"]:
            return f'singletonSite {site["abi"]} {site["targets"][0]}'
        return (f'.known {site["abi"]} ⟨{site["initial"]}, {site["updates"]}, '
                f'{site["targets"]}⟩')

    def body(row):
        # The checker uses site membership, so repeated identical effects
        # need only one witness. The JSON inventory keeps every occurrence.
        sites = ", ".join(dict.fromkeys(map(call, row["sites"])))
        return (f'⟨0x{row["implementation"]}, {row["rank"]}, {row["abi_id"]}, {effects(row["direct"])}, '
                f'[{sites}], {effects(row["effects"])}⟩')

    def tree(lo, hi):
        if hi - lo == 1:
            return f"(.leaf {lo} {body(rows[lo])})"
        mid = (lo + hi) // 2
        return f"(.fork {mid} {tree(lo, mid)}\n{tree(mid, hi)})"

    parts, proofs = [], []

    def split(lo, hi):
        if hi - lo <= 128:
            parts.append(f"def part{lo} : Graph := {tree(lo, hi)}")
            proofs.append(f"theorem pass{lo} : checkPart graph part{lo} = true := by decide +kernel")
            return f"part{lo}", f"pass{lo}"
        mid = (lo + hi) // 2
        a, ha = split(lo, mid)
        b, hb = split(mid, hi)
        return f"(.fork {mid} {a} {b})", f"(combine {mid} {ha} {hb})"

    graph, proof = split(0, len(rows))
    return "\n".join(["""import Solver.CallGraph
import Solver.AxiomGate
open Solver.CallGraph
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def singletonSite (abi j : Nat) : Site := .known abi ⟨[j], [], [j]⟩
""", *parts, f"def graph : Graph := {graph}", *proofs,
        f"theorem replay : Verified graph := verified {proof}", """
run_meta do
  unless Klean.constantOk (← Lean.getEnv) ``replay do
    throwError "call graph audit failed"
"""])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    inputs = ap.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--work-dir", type=Path, help="snapshot of .ll translation units")
    inputs.add_argument("--ir", type=Path, help="one .ll translation unit")
    ap.add_argument("--pack", type=Path)
    ap.add_argument("--owned", action="append", default=[], help="mutable global with ownership obligation")
    ap.add_argument("--require-frame", action="append", default=[],
                    metavar="IMPLEMENTATION:BLOCK:INDEX:EFFECT",
                    help="require an external resource or write frame as a theorem premise "
                         "at an unresolved site identified by --json")
    ap.add_argument("--cache", type=Path, help="SQLite summary cache")
    ap.add_argument("--json", type=Path)
    ap.add_argument("--out-lean", type=Path)
    ap.add_argument("--propose-only", action="store_true", help="skip replay and cache writes")
    args = ap.parse_args()
    paths = ([(args.ir.name, args.ir)] if args.ir else
             [(p.relative_to(args.work_dir).as_posix(), p) for p in sorted(args.work_dir.rglob("*.ll"))])
    rules = summary.load_pack(args.pack) if args.pack else {}
    rows = [r for unit, path in paths for r in scan(unit, path, set(args.owned), rules)]
    if not rows:
        ap.error("no definitions in input")
    try:
        graph = resolve(rows, rules, set(args.require_frame))
    except ValueError as err:
        ap.error(str(err))
    sources = [__file__, indirect.__file__, summary.__file__, extract.__file__, summary.flow.__file__,
               ROOT / "lean-toolchain", ROOT / "lake-manifest.json",
               ROOT / "solver/Solver/Machine/Relocation.lean",
               *sorted((ROOT / "solver/Solver/Core").glob("*.lean")),
               *sorted((ROOT / "solver/Solver/CallGraph").glob("*.lean"))]
    if args.pack:
        sources.append(args.pack)
    version = digest([VERSION, fingerprint(sources), sorted(args.owned), sorted(args.require_frame)])
    with closing(sqlite3.connect(args.cache or ":memory:")) as db:
        db.execute("CREATE TABLE IF NOT EXISTS summaries (id TEXT PRIMARY KEY, effects TEXT NOT NULL)")
        components, hits = infer(rows, graph, version, db)
        code = render(rows)
        if args.out_lean:
            args.out_lean.write_text(code)
        if not args.propose_only:
            subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                           input=code, text=True, cwd=ROOT, check=True)
            with db:
                db.executemany("INSERT OR REPLACE INTO summaries VALUES (?, ?)",
                               [(c["key"], json.dumps(c["effects"])) for c in components])
    stats = dict(functions=len(rows), components=len(components), cache_hits=hits,
                 recursive=sum(c["recursive"] for c in components),
                 resolved_indirect=sum(bool(s["targets"]) and s["indirect"]
                                       for r in rows for s in r["sites"]),
                 open_sites=sum(not s["targets"] for r in rows for s in r["sites"]),
                 frames={e: sum(e not in r["effects"] for r in rows) for e in ("resource", "write")},
                 replayed=not args.propose_only)
    if args.json:
        args.json.write_text(json.dumps(dict(stats=stats, version=version, components=components,
                                             required_frames=args.require_frame, owned=args.owned, rows=rows), indent=1))
    print(json.dumps(stats))


if __name__ == "__main__":
    main()
