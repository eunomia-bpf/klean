"""Infer counter summaries over a snapshot of LLVM IR and replay them in Lean.

A declarative pack names the actions: `acquire` adds one to a counter,
`release` subtracts one and `requires` needs it to be positive. Nesting is
allowed. Other constant additions to a global counter declared by the pack
are weighted actions; any other uncovered write to it leaves no summary. For every function the search proposes an entry requirement, a peak,
the alternative net changes and the net heights of each block. Lean checks
all of them on the projected call graph (`Solver.Resource.check`). Where the
control-flow graph alone gives no bounded height, or several net changes,
blocks are first split on zero/nonzero values (`path_facts`).

Indirect calls, unmatched assembly and functions without a definition in the
snapshot are assumed not to change the counter. That assumption and the
correspondence between IR and execution remain premises of the theorem.
Rules with exclusions, conditional acquisition or per-object names are not
counters; functions using them, and their callers, receive no summary.

  python3 solver/flow/resource_tx.py --work-dir ir --pack pack.toml \\
      --out-dir out --json report.json
"""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import subprocess
import sys

import path_facts
import summary
from summary import extract, flow
from scc_summary import tarjan

ROOT = Path(__file__).resolve().parents[2]
PREFIX = {"acq": "acq", "rel": "rel", "req": "need"}


def effects_of(rule, resource):
    """Counter actions of one pack rule, or None if the rule is not a counter."""
    acts = []
    for effect in rule:
        if not isinstance(effect, str):
            if effect["resource"] == resource:
                return None
            continue
        prefix, _, name = effect.partition(":")
        if "{" in name:
            return None
        if name != resource:
            continue
        if prefix not in PREFIX:
            return None
        acts.append(PREFIX[prefix])
    return acts


def primitive(kind, n):
    """Requirement, peak and net change of one action."""
    return {"acq": (0, n, (n,)), "rel": (n, 0, (-n,)), "need": (1, 0, (0,))}[kind]


def counters(rules, resource):
    """Globals whose unit increment the pack declares to acquire the resource."""
    return {key[1] for key, role in rules.items() if key[0] == "asm_globals"
            and effects_of(rules.get(("asm", role + "Inc"), []), resource) == ["acq"]}


def update(site, selector, bound, flags):
    """Actions of an uncovered instruction on a bound counter, or None if its
    effect is not determined by the template and a constant operand."""
    op = selector[2] if selector[0] == "asm_globals" else None
    if op == "read":
        return []
    values = [re.fullmatch(r"i(\d+) (-?\d+)", o) for o in site["operands"]
              if not any(o.endswith(" @" + name) for name in bound)]
    if len(values) != 1 or not values[0]:
        return None
    width, value = int(values[0][1]), int(values[0][2])
    if op in ("add", "sub", "xadd"):
        value = -value if op == "sub" else value
        return [("acq" if value > 0 else "rel", abs(value))] if value else []
    mask = (1 << width) - 1
    if op == "and" and (value | flags) & mask == mask:
        return []
    if op == "or" and value & mask & ~flags == 0:
        return []
    return None


def scan(unit, path, rules, resource, flags=0):
    """Keep the control flow, the ordered counter actions and the direct calls."""
    bound = counters(rules, resource)
    for fn in extract.iter_functions(path.read_text()):
        name = fn["name"]
        if not name:
            raise ValueError(f"unrecognized definition in {unit}")
        row = dict(unit=unit, name=name, blocks=None, reason=None, open=False,
                   local=bool(re.match(r"define\s+(?:internal|private)\s", fn["header"])))
        labels = {label: i for i, (label, _) in enumerate(fn["blocks"])}
        cfg = flow.cfg_of_fn(fn)
        if not labels or len(labels) != cfg["n"]:
            row["reason"] = "unsupported control flow"
            yield row
            continue
        blocks, code = [], []
        facts = path_facts.Function(fn)
        for _, block in fn["blocks"]:
            term = block[-1] if block else {}
            op = term.get("op")
            targets = [term[k] for k in ("target", "t", "f", "default") if k in term]
            targets += list(term.get("other", []))
            targets += [dst for _, dst in term.get("cases", [])]
            if (op not in ("br", "cbr", "switch", "callbr", "ret", "unreachable")
                    or (op == "callbr" and "site" not in term)
                    or any(t.lstrip("%") not in labels for t in targets)
                    or any(i["op"] in ("extram", "invoke") for i in block)):
                row["reason"] = "unsupported control flow"
                break
            acts, steps = [], []
            for ins in block:
                if ins["op"] in path_facts.EVALUATED or path_facts.is_expect(ins):
                    if ins.get("result"):
                        steps.append(("def", ins))
                    continue
                # Any other result is unknown, including on a repeated visit.
                if ins["op"] != "phi" and ins.get("result") and ins["op"] not in ("call", "callbr"):
                    steps.append(("value", ins["result"]))
                before = len(acts)
                if "site" in ins:
                    selector = extract.asm_selector(ins["site"])
                elif ins["op"] in ("call", "callbr"):
                    if ins["indirect"]:
                        row["open"] = True
                        steps.append(("value", ins.get("result")))
                        continue
                    selector = ("calls", ins["callee"])
                else:
                    continue
                rule = summary.lookup(selector, rules)
                if rule is not None:
                    found = effects_of(rule, resource)
                    if found is None:
                        row["reason"] = "rule is not a counter action"
                        break
                    acts += [(a, 1) for a in found]
                elif "site" in ins:
                    if any(o.endswith(" @" + n) for o in ins["site"]["operands"] for n in bound):
                        found = update(ins["site"], selector, bound, flags)
                        if found is None:
                            row["reason"] = "unmodeled counter update"
                            break
                        acts += found
                    else:
                        row["open"] = True
                else:
                    acts.append(("call", ins["callee"]))
                # Keep each action in order with the value it defines.
                if ins["op"] in ("call", "callbr"):
                    steps.append(("value", ins.get("result")))
                for act in acts[before:]:
                    result = ins.get("result") if act[0] == "call" else None
                    steps.append(("act", (act, result)))
            if row["reason"]:
                break
            blocks.append(dict(acts=acts, succ=[], ret=op == "ret"))
            code.append(steps)
        if not row["reason"]:
            for src, dst in cfg["edges"]:
                blocks[src]["succ"].append(dst)
            row["blocks"], row["code"], row["facts"] = blocks, code, facts
        yield row


def resolve(rows):
    """Local linkage wins. Otherwise require a unique public definition."""
    local, public = {}, defaultdict(list)
    for i, row in enumerate(rows):
        key = row["unit"], row["name"]
        if key in local:
            raise ValueError(f"duplicate definition: {key}")
        local[key] = i
        if not row["local"]:
            public[row["name"]].append(i)
    graph, choices = {}, {}
    for i, row in enumerate(rows[:]):
        edges = set()
        for b, block in enumerate(row["blocks"] or []):
            acts, targets = [], []
            for kind, callee in block["acts"]:
                if kind != "call":
                    acts.append((kind, callee))
                    targets.append((kind, callee))
                    continue
                j = local.get((row["unit"], callee))
                if j is None:
                    found = public.get(callee, [])
                    if not found:
                        row["open"] = True
                        targets.append(None)
                        continue
                    j = found[0]
                    if len(found) > 1:
                        # Which definition is linked is unknown. Allow each of them.
                        if callee not in choices:
                            choices[callee] = len(rows)
                            rows.append(choice(callee, found))
                            graph[choices[callee]] = sorted(found)
                        j = choices[callee]
                acts.append(("call", j))
                targets.append(("call", j))
                edges.add(j)
            block["acts"] = acts
            if "code" in row:
                # Point each ordered action at its resolved callee.
                resolved = iter(targets)
                steps = []
                for kind, item in row["code"][b]:
                    if kind == "act":
                        act, result = next(resolved), item[1]
                        if act is None:
                            continue
                        item = act, result
                    steps.append((kind, item))
                row["code"][b] = steps
        graph[i] = sorted(edges)
    return graph


def choice(name, found):
    """A function which calls any one of several definitions and returns."""
    arms = [dict(acts=[("call", j)], succ=[], ret=True) for j in found]
    entry = dict(acts=[], succ=list(range(1, len(found) + 1)), ret=False)
    return dict(unit="*", name=name, blocks=[entry, *arms], reason=None, open=False, local=False)


def explore(blocks, summaries, limit):
    """Reachable block heights under the given callee summaries."""
    heights = [set() for _ in blocks]
    heights[0].add(0)
    todo = [(0, 0)]
    low = high = 0
    deltas = set()
    while todo:
        b, h = todo.pop()
        block = blocks[b]
        now = {h}
        for kind, callee in block["acts"]:
            req, peak, out = summaries[callee] if kind == "call" else primitive(kind, callee)
            for x in now:
                low, high = min(low, x - req), max(high, x + peak)
            now = {x + d for x in now for d in out}
            if len(now) > limit:
                return None
        for x in now:
            high = max(high, x)
            if block["ret"]:
                deltas.add(x)
            for j in block["succ"]:
                if x not in heights[j]:
                    if len(heights[j]) >= limit:
                        return None
                    heights[j].add(x)
                    todo.append((j, x))
    return (-low, high, tuple(sorted(deltas))), [sorted(s) for s in heights]


def fixed_point(rows, members, summaries, limit):
    """Iterate one component from the empty summary. Return why it failed."""
    summaries.update((i, (0, 0, ())) for i in members)
    for _ in range(limit + 2):
        changed = False
        for i in members:
            found = explore(rows[i]["blocks"], summaries, limit)
            if found is None:
                return "unbounded height"
            changed |= found[0] != summaries[i]
            summaries[i], rows[i]["heights"] = found
        if not changed:
            return None
    return "no fixed point"


def refine(rows, members, summaries, variants, bad, limit, nodes):
    """Split the component on values where that can sharpen its summaries."""
    calls = (j for i in members for block in rows[i]["blocks"]
             for kind, j in block["acts"] if kind == "call")
    if not (bad or any(len(summaries[i][2]) > 1 for i in members)
            or any(j in variants for j in calls)):
        return bad
    saved = {i: (rows[i]["blocks"], rows[i].get("heights"), summaries[i]) for i in members}
    for i in members:
        split = rows[i]["facts"].split(rows[i]["code"], variants, nodes) if "code" in rows[i] else None
        if split:
            rows[i]["blocks"] = split
    failed = fixed_point(rows, members, summaries, limit)
    if not failed:
        return None
    for i, (blocks, heights, found) in saved.items():
        rows[i]["blocks"], rows[i]["heights"], summaries[i] = blocks, heights, found
    return bad


def add_variants(rows, i, summaries, variants, limit):
    """Give a function with several net changes one variant per kind of result."""
    row = rows[i]
    if len(summaries[i][2]) < 2 or not any(b.get("result") for b in row["blocks"]):
        return
    found = []
    for fact in (path_facts.NONZERO, path_facts.ZERO):
        blocks = path_facts.restrict(row["blocks"], fact)
        found.append((fact, blocks, explore(blocks, summaries, limit)))
    if any(f is None for *_, f in found) or all(f[0][2] == summaries[i][2] for *_, f in found):
        return
    keys = []
    for fact, blocks, (total, heights) in found:
        keys.append(len(rows))
        summaries[len(rows)] = total
        rows.append(dict(unit="*", name=f'{row["name"]}|{fact}', local=True, reason=None,
                         blocks=blocks, heights=heights, summary=total, open=row["open"],
                         active=row["active"]))
    variants[i] = tuple(keys)


def infer(rows, graph, limit, nodes=1024):
    """Callee components first. Recursion iterates from the empty summary."""
    summaries, variants = {}, {}
    for members in tarjan(graph):
        inside = set(members)
        bad = next((rows[i]["reason"] for i in members if rows[i]["reason"]), None)
        if not bad and any(j not in inside and rows[j]["reason"] for i in members for j in graph[i]):
            bad = "callee without summary"
        if not bad:
            bad = fixed_point(rows, members, summaries, limit)
            bad = refine(rows, members, summaries, variants, bad, limit, nodes)
        for i in members:
            if bad:
                rows[i]["reason"] = rows[i]["reason"] or bad
                summaries.pop(i, None)
            else:
                rows[i]["summary"] = summaries[i]
                rows[i]["open"] |= any(rows[j]["open"] for j in graph[i])
                rows[i]["active"] = any(
                    kind != "call" or rows[j].get("active")
                    for block in rows[i]["blocks"] for kind, j in block["acts"])
        if not bad:
            # A member of a cycle is active when any member is.
            active = any(rows[i]["active"] for i in members)
            opened = any(rows[i]["open"] for i in members)
            for i in members:
                rows[i].update(active=active, open=opened)
            for i in members:
                add_variants(rows, i, summaries, variants, limit)


def category(row):
    req, _, deltas = row["summary"]
    if not deltas:
        return "no return"
    if deltas != (0,):
        return "nonzero net change"
    return "balanced, entry requirement" if req else "balanced, no requirement"


def integer(n):
    return str(n) if n >= 0 else f"({n})"


def ints(values):
    return "[" + ", ".join(map(integer, values)) + "]"


def render(rows, keys):
    def act(kind, callee):
        if kind == "need":
            return ".need"
        return f".{kind} {keys[callee] if kind == 'call' else callee}"

    def body(i):
        row = rows[i]
        req, peak, deltas = row["summary"]
        blocks = ", ".join(
            f'⟨[{", ".join(act(*a) for a in b["acts"])}], {b["succ"]}, '
            f'{str(b["ret"]).lower()}, {ints(h)}⟩'
            for b, h in zip(row["blocks"], row["heights"]))
        return f"⟨⟨{req}, {peak}, {ints(deltas)}⟩, [{blocks}]⟩"

    order = list(keys)
    parts, proofs = [], []

    def tree(lo, hi):
        if hi - lo == 1:
            return f"(.leaf {lo} {body(order[lo])})"
        mid = (lo + hi) // 2
        return f"(.fork {mid} {tree(lo, mid)}\n{tree(mid, hi)})"

    def split(lo, hi):
        if hi - lo <= 64:
            parts.append(f"def part{lo} : Tree := {tree(lo, hi)}")
            proofs.append(f"theorem pass{lo} : checkPart graph part{lo} = true := by decide +kernel")
            return f"part{lo}", f"pass{lo}"
        mid = (lo + hi) // 2
        a, ha = split(lo, mid)
        b, hb = split(mid, hi)
        return f"(.fork {mid} {a} {b})", f"(combine {mid} {ha} {hb})"

    graph, proof = split(0, len(order))
    return "\n".join(["""import Solver.Resource.FlowLift
import Solver.AxiomGate
open Solver.Resource
set_option maxRecDepth 100000
set_option maxHeartbeats 0""", *parts, f"def graph : Tree := {graph}", *proofs,
        f"theorem checked : check graph = true := {proof}",
        "theorem replay (f : Nat) : Verified graph f := verified checked f", """
run_meta do
  unless Klean.constantOk (← Lean.getEnv) ``replay do
    throwError "resource summary audit failed"
"""])


def analyze(paths, rules, resource, limit, flags=0):
    rows = [r for unit, path in paths for r in scan(unit, path, rules, resource, flags)]
    graph = resolve(rows)
    infer(rows, graph, limit)
    keys = {}
    for i, row in enumerate(rows):
        if "summary" in row:
            keys[i] = len(keys)
    return rows, keys


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    inputs = ap.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--work-dir", type=Path, help="snapshot of .ll translation units")
    inputs.add_argument("--ir", type=Path, help="one .ll translation unit")
    ap.add_argument("--pack", type=Path, required=True)
    ap.add_argument("--resource", help="counter to analyze if the pack names several")
    ap.add_argument("--root", action="append", default=[], metavar="NAME",
                    help="entered with the counter at zero; fail if it requires more")
    ap.add_argument("--limit", type=int, default=16, help="most heights per block")
    ap.add_argument("--flag-mask", type=lambda s: int(s, 0), default=0,
                    help="counter bits that are flags; and/or confined to them is no change")
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--json", type=Path)
    ap.add_argument("--propose-only", action="store_true", help="skip Lean replay")
    args = ap.parse_args()
    rules = summary.load_pack(args.pack)
    names = sorted({e.partition(":")[2] for key, rule in rules.items()
                    if key[0] in ("calls", "asm") for e in rule
                    if isinstance(e, str) and e.partition(":")[0] in ("acq", "rel")})
    resource = args.resource or (names[0] if len(names) == 1 else None)
    if resource not in names:
        ap.error(f"--resource must be one of {names}")
    paths = ([(args.ir.name, args.ir)] if args.ir else
             [(p.relative_to(args.work_dir).as_posix(), p)
              for p in sorted(args.work_dir.rglob("*.ll"))])
    rows, keys = analyze(paths, rules, resource, args.limit, args.flag_mask)
    if not keys:
        ap.error("no function has a summary")
    args.out_dir.mkdir(parents=True, exist_ok=True)
    source = args.out_dir / "ResourceReplay.lean"
    source.write_text(render(rows, keys))
    if not args.propose_only:
        subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true",
                        str(source.resolve())], cwd=ROOT, check=True)
    certified = [rows[i] for i in keys if rows[i]["unit"] != "*"]
    defined = [r for r in rows if r["unit"] != "*"]
    active = [r for r in certified if r["active"]]
    roots = {name: [r.get("summary", [None])[0] for r in defined if r["name"] == name]
             for name in args.root}
    rejected = sorted(name for name, reqs in roots.items() if reqs != [0])
    stats = dict(
        resource=resource, flag_mask=args.flag_mask, functions=len(defined), summarized=len(certified),
        active=len(active), preserving=len(certified) - len(active),
        active_categories=dict(Counter(map(category, active))),
        without_assumed_callees=sum(not r["open"] for r in certified),
        active_without_assumed_callees=sum(not r["open"] for r in active),
        unsummarized=dict(Counter(r["reason"] for r in defined if "summary" not in r)),
        rejected_roots=rejected, replayed=not args.propose_only)
    if args.json:
        listing = [dict(key=k, unit=rows[i]["unit"], name=rows[i]["name"],
                        req=rows[i]["summary"][0], peak=rows[i]["summary"][1],
                        deltas=rows[i]["summary"][2], active=rows[i]["active"],
                        assumed_callees=rows[i]["open"])
                   for i, k in keys.items() if rows[i]["unit"] != "*"]
        args.json.write_text(json.dumps(dict(stats=stats, functions=listing), indent=1))
    print(json.dumps(stats))
    return 1 if rejected else 0


if __name__ == "__main__":
    sys.exit(main())
