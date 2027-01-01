"""Infer counter summaries over a snapshot of LLVM IR and replay them in Lean.

A declarative pack names the actions: `acquire` adds one to a counter,
`release` subtracts one and `requires` needs it to be positive. Nesting is
allowed. Other constant additions to a global counter declared by the pack
are weighted actions; any other uncovered write to it leaves no summary. So does
an LLVM instruction other than a load that names such a counter, since it may
write it or let its address escape, and an assembly template that spells the
counter's symbol. Writes through a pointer obtained elsewhere
remain part of the premise below. For every function the search proposes an entry requirement, a peak,
the alternative net changes and the net heights of each block. Lean checks
all of them on the projected call graph (`Solver.Resource.check`).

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


def exposes(line, names):
    """A non-assembly instruction, other than a load, naming one of the globals."""
    line = line.strip()
    if line.startswith((";", "#")) or extract.INLINE_ASM.search(line):
        return False
    if re.match(rf"(?:%{extract.SYMBOL}\s*=\s*)?load\s", line):
        return False
    return any(names_global(line, n) for n in names)


def names_global(text, name):
    """LLVM spells one global as @g or @"g", with hex escapes inside quotes."""
    return any(name == re.sub(r"\\(\\|[0-9a-fA-F]{2})",
                              lambda m: "\\" if m[1] == "\\" else chr(int(m[1], 16)),
                              symbol.strip('"'))
               for symbol in re.findall(rf"@({extract.SYMBOL})", text))


def template_names(site, names):
    """The assembler text itself spells one of the symbols, so the instruction
    may access it without any operand. `$` before a name is an operand prefix."""
    text = extract.asm_text(site)
    return any(re.search(rf"(?<![\w.]){re.escape(n)}(?![\w.$])", text) for n in names)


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
        if any(exposes(line, bound) for line in fn["body"]):
            row["reason"] = "unmodeled counter update"
            yield row
            continue
        blocks = []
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
            acts = []
            for ins in block:
                if "site" in ins:
                    selector = extract.asm_selector(ins["site"])
                elif ins["op"] in ("call", "callbr"):
                    if ins["indirect"]:
                        row["open"] = True
                        continue
                    selector = ("calls", ins["callee"])
                else:
                    continue
                if "site" in ins and template_names(ins["site"], bound):
                    row["reason"] = "unmodeled counter update"
                    break
                rule = summary.lookup(selector, rules)
                if rule is not None:
                    found = effects_of(rule, resource)
                    if found is None:
                        row["reason"] = "rule is not a counter action"
                        break
                    acts += [(a, 1) for a in found]
                elif "site" in ins:
                    if any(names_global(o, n) for o in ins["site"]["operands"] for n in bound):
                        found = update(ins["site"], selector, bound, flags)
                        if found is None:
                            row["reason"] = "unmodeled counter update"
                            break
                        acts += found
                    else:
                        row["open"] = True
                else:
                    acts.append(("call", ins["callee"]))
            if row["reason"]:
                break
            blocks.append(dict(acts=acts, succ=[], ret=op == "ret"))
        if not row["reason"]:
            for src, dst in cfg["edges"]:
                blocks[src]["succ"].append(dst)
            row["blocks"] = blocks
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
        for block in row["blocks"] or []:
            acts = []
            for kind, callee in block["acts"]:
                if kind != "call":
                    acts.append((kind, callee))
                    continue
                j = local.get((row["unit"], callee))
                if j is None:
                    found = public.get(callee, [])
                    if not found:
                        row["open"] = True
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
                edges.add(j)
            block["acts"] = acts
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


def infer(rows, graph, limit):
    """Callee components first. Recursion iterates from the empty summary."""
    summaries = {}
    for members in tarjan(graph):
        inside = set(members)
        bad = next((rows[i]["reason"] for i in members if rows[i]["reason"]), None)
        if not bad and any(j not in inside and rows[j]["reason"] for i in members for j in graph[i]):
            bad = "callee without summary"
        if not bad:
            summaries.update((i, (0, 0, ())) for i in members)
            for _ in range(limit + 2):
                changed = False
                for i in members:
                    found = explore(rows[i]["blocks"], summaries, limit)
                    if found is None:
                        bad = "unbounded height"
                        break
                    changed |= found[0] != summaries[i]
                    summaries[i], rows[i]["heights"] = found
                if bad or not changed:
                    break
            else:
                bad = "no fixed point"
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


def infer_net(rows, graph, limit, blocked):
    """Requirement and net change for functions without a bounded summary.

    Peaks are fixed at zero, so recursion which holds the counter converges.
    Rows in `blocked` were rejected by the scan and are never summarized.
    """
    summaries = {i: (r["summary"][0], 0, r["summary"][2])
                 for i, r in enumerate(rows) if "summary" in r}
    for members in tarjan(graph):
        inside = set(members)
        if any(i in summaries or i in blocked for i in members) or any(
                j not in inside and j not in summaries for i in members for j in graph[i]):
            continue
        summaries.update((i, (0, 0, ())) for i in members)
        heights = {}
        # A large component needs a round per link of its longest call chain.
        for _ in range(len(members) + limit + 2):
            changed = False
            for i in members:
                found = explore(rows[i]["blocks"], summaries, limit)
                if found is None:
                    break
                (req, _, deltas), heights[i] = found
                changed |= (req, 0, deltas) != summaries[i]
                summaries[i] = req, 0, deltas
            if found is None or not changed:
                break
        if found is None or changed:
            for i in members:
                del summaries[i]
            continue
        opened = any(rows[i]["open"] or any(rows[j]["open"] for j in graph[i]) for i in members)
        active = any(kind != "call" or (j not in inside and rows[j]["active"])
                     for i in members for block in rows[i]["blocks"] for kind, j in block["acts"])
        for i in members:
            rows[i].update(net=summaries[i], heights=heights[i], open=opened, active=active)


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


def render_fn(row, keys):
    def act(kind, callee):
        if kind == "need":
            return ".need"
        return f".{kind} {keys[callee] if kind == 'call' else callee}"

    req, peak, deltas = row.get("summary") or row["net"]
    blocks = ", ".join(
        f'⟨[{", ".join(act(*a) for a in b["acts"])}], {b["succ"]}, '
        f'{str(b["ret"]).lower()}, {ints(h)}⟩'
        for b, h in zip(row["blocks"], row["heights"]))
    return f"⟨⟨{req}, {peak}, {ints(deltas)}⟩, [{blocks}]⟩"


def closure(rows, roots):
    """`roots` and everything they call: the table `checkNet` needs."""
    seen, todo = set(roots), list(roots)
    while todo:
        for block in rows[todo.pop()]["blocks"]:
            for kind, j in block["acts"]:
                if kind == "call" and j not in seen:
                    seen.add(j)
                    todo.append(j)
    return {i: k for k, i in enumerate(sorted(seen))}


def render(rows, keys, net={}):
    parts = []

    def table(keys, part, whole, check, join):
        order, proofs = list(keys), []

        def tree(lo, hi):
            if hi - lo == 1:
                return f"(.leaf {lo} {render_fn(rows[order[lo]], keys)})"
            mid = (lo + hi) // 2
            return f"(.fork {mid} {tree(lo, mid)}\n{tree(mid, hi)})"

        def split(lo, hi):
            if hi - lo <= 64:
                parts.append(f"def {part}{lo} : Tree := {tree(lo, hi)}")
                proofs.append(f"theorem {part}Pass{lo} : {check}Part {whole} {part}{lo} = true "
                              ":= by decide +kernel")
                return f"{part}{lo}", f"{part}Pass{lo}"
            mid = (lo + hi) // 2
            a, ha = split(lo, mid)
            b, hb = split(mid, hi)
            return f"(.fork {mid} {a} {b})", f"({join} {mid} {ha} {hb})"

        top, proof = split(0, len(order))
        parts.extend([f"def {whole} : Tree := {top}", *proofs,
                      f"theorem {whole}Checked : {check} {whole} = true := {proof}"])

    table(keys, "part", "graph", "check", "combine")
    parts.append("theorem replay (f : Nat) : Verified graph f := verified graphChecked f")
    names = ["replay"]
    if net:
        table(net, "netPart", "netGraph", "checkNet", "combineNet")
        names.append("netGraphChecked")
    audits = "".join(f"""  unless Klean.constantOk (← Lean.getEnv) ``{name} do
    throwError "resource summary audit failed"
""" for name in names)
    return "\n".join(["""import Solver.Resource.FlowLift
import Solver.Resource.Net
import Solver.AxiomGate
open Solver.Resource
set_option maxRecDepth 100000
set_option maxHeartbeats 0""", *parts, f"""
run_meta do
{audits}"""])


def analyze(paths, rules, resource, limit, flags=0):
    rows = [r for unit, path in paths for r in scan(unit, path, rules, resource, flags)]
    graph = resolve(rows)
    blocked = {i for i, row in enumerate(rows) if row["reason"]}
    infer(rows, graph, limit)
    infer_net(rows, graph, limit, blocked)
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
    unbounded = [i for i, r in enumerate(rows) if "net" in r]
    source.write_text(render(rows, keys, closure(rows, unbounded)))
    if not args.propose_only:
        subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true",
                        str(source.resolve())], cwd=ROOT, check=True)
    certified = [rows[i] for i in keys if rows[i]["unit"] != "*"]
    defined = [r for r in rows if r["unit"] != "*"]
    active = [r for r in certified if r["active"]]
    net = [rows[i] for i in unbounded if rows[i]["unit"] != "*"]
    roots = {name: [(r.get("summary") or r.get("net") or [None])[0] for r in defined if r["name"] == name]
             for name in args.root}
    rejected = sorted(name for name, reqs in roots.items() if reqs != [0])
    stats = dict(
        resource=resource, flag_mask=args.flag_mask, functions=len(defined), summarized=len(certified),
        active=len(active), preserving=len(certified) - len(active),
        active_categories=dict(Counter(map(category, active))),
        without_assumed_callees=sum(not r["open"] for r in certified),
        active_without_assumed_callees=sum(not r["open"] for r in active),
        unsummarized=dict(Counter(r["reason"] for r in defined if "summary" not in r)),
        net_only=len(net), net_only_categories=dict(Counter(
            category(dict(summary=r["net"])) for r in net if r["active"])),
        rejected_roots=rejected, replayed=not args.propose_only)
    if args.json:
        listing = [dict(key=k, unit=rows[i]["unit"], name=rows[i]["name"],
                        req=rows[i]["summary"][0], peak=rows[i]["summary"][1],
                        deltas=rows[i]["summary"][2], active=rows[i]["active"],
                        assumed_callees=rows[i]["open"])
                   for i, k in keys.items() if rows[i]["unit"] != "*"]
        # Underflow freedom and net change only: these have no peak.
        unpeaked = [dict(unit=r["unit"], name=r["name"], req=r["net"][0], deltas=r["net"][2],
                         active=r["active"], assumed_callees=r["open"]) for r in net]
        args.json.write_text(json.dumps(
            dict(stats=stats, functions=listing, net_only=unpeaked), indent=1))
    print(json.dumps(stats))
    return 1 if rejected else 0


if __name__ == "__main__":
    sys.exit(main())
