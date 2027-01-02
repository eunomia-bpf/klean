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
snapshot are assumed not to change the counter. The kinds are recorded
separately (`indirect`, `assembly`, `undefined`) and propagated through the
call graph, so the statistics can name the largest premise to discharge. That
assumption and the correspondence between IR and execution remain premises
of the theorem.
Rules with exclusions, conditional acquisition or per-object names are not
counters; functions using them, and their callers, receive no summary.

Where a component of the call graph has no bounded height, or a summary has an
entry requirement or several net changes, blocks are copied per outcome of the
SSA values which more than one block branches on. Lean checks the copy against
the original blocks, definitions and branch arms (`checkSplits`), so the premise
is stated over the original graph. Distinct values are never related.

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


def flag_masks(rules):
    """Bits each bound counter keeps as flags, from the pack's [flag_masks]."""
    return {key[1]: mask for key, mask in rules.items() if key[0] == "flag_masks"}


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


def scan(unit, path, rules, resource, flags=0, masks=None):
    """Keep the control flow, the ordered counter actions and the direct calls."""
    bound = counters(rules, resource)
    masks = flag_masks(rules) if masks is None else masks
    for fn in extract.iter_functions(path.read_text()):
        name = fn["name"]
        if not name:
            raise ValueError(f"unrecognized definition in {unit}")
        row = dict(unit=unit, name=name, blocks=None, reason=None, open=False,
                   assumptions=set(),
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
                        row["assumptions"].add("indirect")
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
                        name = next(n for n in bound if any(names_global(o, n)
                                                            for o in ins["site"]["operands"]))
                        found = update(ins["site"], selector, bound, flags | masks.get(name, 0))
                        if found is None:
                            row["reason"] = "unmodeled counter update"
                            break
                        acts += found
                    else:
                        row["assumptions"].add("assembly")
                        row["open"] = True
                else:
                    acts.append(("call", ins["callee"]))
            if row["reason"]:
                break
            blocks.append(dict(acts=acts, succ=[], ret=op == "ret"))
        if not row["reason"]:
            for src, dst in cfg["edges"]:
                blocks[src]["succ"].append(dst)
            add_branches(blocks, fn["blocks"], labels)
            row["blocks"] = blocks
        yield row


def add_branches(blocks, source, labels):
    """Number the values which two blocks branch on. Record where each is
    defined and which outcome of it each arm needs."""
    conds = [b[-1]["cond"] if b and b[-1]["op"] == "cbr" else "" for _, b in source]
    uses = Counter(c for c in conds if c.startswith("%"))
    ids = {name: v for v, name in enumerate(sorted(c for c, n in uses.items() if n > 1))}
    if not ids:
        return
    for block, cond, (_, ins) in zip(blocks, conds, source):
        block["defs"] = sorted({ids[i["result"]] for i in ins if i.get("result") in ids})
        block["test"] = ids.get(cond)
        if cond in ids:
            block["arms"] = [(labels[ins[-1][side].lstrip("%")], (ids[cond], side == "t"))
                             for side in ("t", "f")]
        else:
            block["arms"] = [(j, None) for j in block["succ"]]


def split(blocks, limit=1024):
    """Copy blocks per known outcome. None if nothing is learned or too large."""
    live = [set() for _ in blocks]
    changed = True
    while changed:
        changed = False
        for b in reversed(range(len(blocks))):
            block = blocks[b]
            found = {block["test"]} - {None}
            for j, _ in block["arms"]:
                found |= live[j]
            found -= set(block["defs"])
            if found != live[b]:
                live[b], changed = found, True
    nodes = {(0, ()): 0}
    order, out = [(0, ())], []
    for b, facts in order:  # grows while iterating
        block = blocks[b]
        kept = {(v, x) for v, x in facts if v not in block["defs"]}
        succ = []
        for j, cond in block["arms"]:
            if cond and (cond[0], not cond[1]) in kept:
                continue
            known = kept | ({cond} if cond else set())
            node = j, tuple(sorted(f for f in known if f[0] in live[j]))
            if node not in nodes:
                if len(order) >= limit:
                    return None
                nodes[node] = len(order)
                order.append(node)
            succ.append(nodes[node])
        out.append(dict(acts=block["acts"], succ=sorted(set(succ)), ret=block["ret"]))
    if not any(facts for _, facts in order):
        return None
    return out, order


ALIAS_RE = re.compile(rf"^@({extract.SYMBOL})\s*=\s*([^\n]*?)\b(alias|ifunc)\s+[^,]*\([^)]*\),\s*ptr\s+@({extract.SYMBOL})(?:\s*,.*)?$")


def aliases_of(text):
    """Function aliases in one translation unit: name to (aliasee, is_local).

    Only a pointer to a function qualifies, so an alias to data leaves no
    entry. An `external` alias is a declaration whose aliasee is bound in
    another unit, so it is left out and calls to it stay assumed.
    """
    found = {}
    for line in text.splitlines():
        if (m := ALIAS_RE.match(line)) and m[3] == "alias":
            tokens = set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", m[2]))
            if tokens & {"external", "available_externally"}:
                continue
            found[m[1]] = (m[4], bool(tokens & {"internal", "private"}))
    return found


def resolve(rows, aliases=None):
    """Local linkage wins. Otherwise require a unique public definition.

    A call through a function alias carries the aliasee's summary. A local
    alias binds in its own unit only; a public alias may bind to any public
    definition of its final aliasee. A name with both public definitions and
    public aliases allows every candidate, as for functions today.
    """
    local, public = {}, defaultdict(list)
    for i, row in enumerate(rows):
        key = row["unit"], row["name"]
        if key in local:
            raise ValueError(f"duplicate definition: {key}")
        local[key] = i
        if not row["local"]:
            public[row["name"]].append(i)
    aliases = aliases or {}

    def resolve_alias(unit, name, seen=()):
        """Rows an alias in one unit may bind to, or None if not an alias."""
        if (unit, name) in seen or (unit, name) not in aliases:
            return [] if (unit, name) in seen else None
        target = aliases[(unit, name)][0]
        if (unit, target) in aliases:
            return resolve_alias(unit, target, seen + ((unit, name),))
        if (unit, target) in local and rows[local[(unit, target)]]["local"]:
            return [local[(unit, target)]]
        return sorted(set(public.get(target, [])))

    def resolve_call(unit, callee):
        """Rows a call may reach, or an empty list if it is assumed."""
        if (unit, callee) in aliases and aliases[(unit, callee)][1]:
            return resolve_alias(unit, callee) or []
        if (unit, callee) in local and rows[local[(unit, callee)]]["local"]:
            return [local[(unit, callee)]]
        found = set(public.get(callee, []))
        for (u, name), (_, is_local) in aliases.items():
            if name == callee and not is_local:
                found.update(resolve_alias(u, name) or [])
        return sorted(found)

    graph, choices = {}, {}
    for i, row in enumerate(rows[:]):
        edges = set()
        for block in row["blocks"] or []:
            acts = []
            for kind, callee in block["acts"]:
                if kind != "call":
                    acts.append((kind, callee))
                    continue
                found = resolve_call(row["unit"], callee)
                if not found:
                    row["assumptions"].add("undefined")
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
    return dict(unit="*", name=name, blocks=[entry, *arms], reason=None, open=False,
                assumptions=set(), local=False)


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


def solve_component(members, blocks, summaries, limit):
    """Least summaries of one component, or the reason there are none."""
    current = dict(summaries)
    current.update((i, (0, 0, ())) for i in members)
    heights = {}
    for _ in range(limit + 2):
        changed = False
        for i in members:
            found = explore(blocks[i], current, limit)
            if found is None:
                return "unbounded height"
            changed |= found[0] != current[i]
            current[i], heights[i] = found
        if not changed:
            return {i: current[i] for i in members}, heights
    return "no fixed point"


def no_weaker(new, old):
    """Every caller satisfied by `old` is satisfied by `new`."""
    return new[0] <= old[0] and new[1] <= old[1] and set(new[2]) <= set(old[2])


def infer(rows, graph, limit):
    """Callee components first. Recursion iterates from the empty summary."""
    summaries = {}
    for members in tarjan(graph):
        inside = set(members)
        bad = next((rows[i]["reason"] for i in members if rows[i]["reason"]), None)
        if not bad and any(j not in inside and rows[j]["reason"] for i in members for j in graph[i]):
            bad = "callee without summary"
        if not bad:
            blocks = {i: rows[i]["blocks"] for i in members}
            solved = solve_component(members, blocks, summaries, limit)
            if isinstance(solved, str) or any(s[0] or len(s[2]) > 1 for s in solved[0].values()):
                copies = {i: found for i in members
                          if "arms" in rows[i]["blocks"][0] and (found := split(blocks[i]))}
                if copies:
                    blocks.update((i, copy) for i, (copy, _) in copies.items())
                    refined = solve_component(members, blocks, summaries, limit)
                    if not isinstance(refined, str) and (
                            isinstance(solved, str) or refined[0] != solved[0]
                            and all(no_weaker(refined[0][i], solved[0][i]) for i in members)):
                        solved = refined
                        for i, (copy, origin) in copies.items():
                            rows[i]["split"] = rows[i]["blocks"], origin
                            rows[i]["blocks"] = copy
            if isinstance(solved, str):
                bad = solved
        if bad:
            for i in members:
                rows[i]["reason"] = rows[i]["reason"] or bad
            continue
        for i in members:
            summaries[i] = rows[i]["summary"] = solved[0][i]
            rows[i]["heights"] = solved[1][i]
        for i in members:
            rows[i]["assumptions"] |= set().union(
                *(rows[j]["assumptions"] for j in graph[i]), set())
            rows[i]["open"] = bool(rows[i]["assumptions"])
            rows[i]["active"] = any(
                kind != "call" or rows[j].get("active")
                for block in rows[i]["blocks"] for kind, j in block["acts"])
        # A member of a cycle is active when any member is.
        active = any(rows[i]["active"] for i in members)
        assumed = set().union(*(rows[i]["assumptions"] for i in members), set())
        for i in members:
            rows[i].update(active=active, open=bool(assumed), assumptions=set(assumed))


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
        assumed = set().union(*(rows[j]["assumptions"] for i in members for j in [i, *graph[i]]))
        active = any(kind != "call" or (j not in inside and rows[j]["active"])
                     for i in members for block in rows[i]["blocks"] for kind, j in block["acts"])
        for i in members:
            rows[i].update(net=summaries[i], heights=heights[i], open=bool(assumed),
                           assumptions=set(assumed), active=active)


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


def render_act(kind, callee, keys):
    if kind == "need":
        return ".need"
    return f".{kind} {keys[callee] if kind == 'call' else callee}"

def render_fn(row, keys):
    req, peak, deltas = row.get("summary") or row["net"]
    blocks = ", ".join(
        f'⟨[{", ".join(render_act(*a, keys) for a in b["acts"])}], {b["succ"]}, '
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


def render_net(rows, keys):
    """The separate table of functions whose summary claims no peak."""
    order, parts, proofs = list(keys), [], []

    def tree(lo, hi):
        if hi - lo == 1:
            return f"(.leaf {lo} {render_fn(rows[order[lo]], keys)})"
        mid = (lo + hi) // 2
        return f"(.fork {mid} {tree(lo, mid)}\n{tree(mid, hi)})"

    def split(lo, hi):
        if hi - lo <= 64:
            parts.append(f"def netPart{lo} : Tree := {tree(lo, hi)}")
            proofs.append(f"theorem netPass{lo} : checkNetPart netGraph netPart{lo} = true "
                          ":= by decide +kernel")
            return f"netPart{lo}", f"netPass{lo}"
        mid = (lo + hi) // 2
        a, ha = split(lo, mid)
        b, hb = split(mid, hi)
        return f"(.fork {mid} {a} {b})", f"(combineNet {mid} {ha} {hb})"

    graph, proof = split(0, len(order))
    return "\n".join([*parts, f"def netGraph : Tree := {graph}", *proofs,
                      f"theorem netChecked : checkNet netGraph = true := {proof}", """
run_meta do
  unless Klean.constantOk (← Lean.getEnv) ``netChecked do
    throwError "resource summary audit failed: netChecked"
"""])


def handler(row):
    """`Resource.Nested.balanced` on a summary with an entry block."""
    req, _, deltas = row["summary"]
    return bool(row["blocks"]) and req == 0 and all(d == 0 for d in deltas)


def render(rows, keys, roots, net={}):
    def outcome(fact):
        return f"({fact[0]}, {str(fact[1]).lower()})"

    def original(block):
        arms = ", ".join(f'({j}, {f"some {outcome(c)}" if c else "none"})'
                         for j, c in block["arms"])
        return (f'⟨[{", ".join(render_act(*a, keys) for a in block["acts"])}], {block["defs"]}, '
                f'[{arms}], {str(block["ret"]).lower()}⟩')

    def copied(i):
        blocks, origin = rows[i]["split"]
        facts = ", ".join(f'({b}, [{", ".join(map(outcome, known))}])' for b, known in origin)
        return f'⟨{keys[i]}, [{", ".join(map(original, blocks))}], [{facts}]⟩'
    order = list(keys)
    parts, proofs = [], []

    def tree(lo, hi):
        if hi - lo == 1:
            return f"(.leaf {lo} {render_fn(rows[order[lo]], keys)})"
        mid = (lo + hi) // 2
        return f"(.fork {mid} {tree(lo, mid)}\n{tree(mid, hi)})"

    def split(lo, hi):
        if hi - lo <= 64:
            parts.append(f"def part{lo} : Tree := {tree(lo, hi)}")
            proofs.append(f"theorem pass{lo} : checkPart graph part{lo} = true := by decide +kernel")
            found = [k for k in range(lo, hi) if handler(rows[order[k]])]
            parts.append(f"def handlers{lo} : List Nat := {found}")
            proofs.append(f"theorem admit{lo} : handlers{lo}.all (Nested.admits graph) = true := "
                          "by decide +kernel")
            return f"part{lo}", f"pass{lo}", f"handlers{lo}", f"admit{lo}"
        mid = (lo + hi) // 2
        a, ha, x, hx = split(lo, mid)
        b, hb, y, hy = split(mid, hi)
        return (f"(.fork {mid} {a} {b})", f"(combine {mid} {ha} {hb})",
                f"({x} ++ {y})", f"(Nested.admitsAppend {hx} {hy})")

    graph, proof, handlers, admitted = split(0, len(order))
    root_thms, audit = [], ["replay", "handlersStart", "nestedReplay"]
    for name in sorted(roots):
        k = roots[name]
        root_thms += [
            f"theorem root{k}Req : (graph.lookup {k}).map (fun F => F.sum.req) = some 0 := by decide +kernel",
            f"""theorem root{k} {{F : Fn}} {{B : Block}} {{u : State}}
    (found : graph.lookup {k} = some F) (first : F.blocks[0]? = some B)
    (run : Steps graph (initial {k} B 0) u) : Safe F.sum 0 u := by
  have req : F.sum.req = 0 := by
    have h := root{k}Req
    rw [found] at h
    simpa using h
  exact sound checked found first (by omega) run"""]
        audit.append(f"root{k}")
    splits = ",\n".join(copied(i) for i in order if "split" in rows[i])
    source = "\n".join(["""import Solver.Resource.FlowLift
import Solver.Resource.Correlated
import Solver.Resource.Nested
import Solver.Resource.Net
import Solver.AxiomGate
open Solver.Resource
set_option maxRecDepth 100000
set_option maxHeartbeats 0""", *parts, f"def graph : Tree := {graph}", *proofs,
        f"theorem checked : check graph = true := {proof}",
        "theorem replay (f : Nat) : Verified graph f := verified checked f",
        f"def splits : List Correlated.Split := [{splits}]",
        "theorem splitsChecked : Correlated.checkSplits graph splits = true := by decide +kernel",
        "theorem replayCorrelated (f : Nat) : Correlated.CorrelatedVerified graph splits f :=\n"
        "  Correlated.verified_correlated checked splitsChecked f",
        f"def handlers : List Nat := {handlers}",
        f"theorem admitted : handlers.all (Nested.admits graph) = true := {admitted}",
        *root_thms, f"""
theorem handlersStart (g : Nat) (m : g ∈ handlers) : ∃ G B, Nested.Handler graph g G B :=
  Nested.admits_handler (List.all_eq_true.mp admitted g m)

/- Which functions a machine starts as handlers is the premise `allowed`.
Executions here follow `graph`. Where `splits` is nonempty, that premise is
stronger than following the original blocks, which only `replayCorrelated`
covers, without nested handlers. -/
theorem nestedReplay (allowed : Nat → Prop) (f c₀ : Nat) (F : Fn) (B : Block)
    (found : graph.lookup f = some F) (first : F.blocks[0]? = some B) (req : F.sum.req ≤ c₀)
    (k : List State) (run : Nested.Steps graph allowed [initial f B c₀] k) :
    Nested.Safe graph f F B c₀ k :=
  Nested.sound checked found first req run

run_meta do
  for name in [{", ".join("``" + n for n in [*audit, "replayCorrelated"])}] do
    unless Klean.constantOk (← Lean.getEnv) name do
      throwError "resource summary audit failed: {{name}}"
"""])
    return source + (render_net(rows, net) if net else "")


def analyze(paths, rules, resource, limit, flags=0):
    rows, aliases = [], {}
    masks = flag_masks(rules)
    for unit, path in paths:
        rows += list(scan(unit, path, rules, resource, flags, masks))
        aliases.update({(unit, name): value
                        for name, value in aliases_of(path.read_text()).items()})
    graph = resolve(rows, aliases)
    blocked = {i for i, row in enumerate(rows) if row["reason"]}
    infer(rows, graph, limit)
    infer_net(rows, graph, limit, blocked)
    keys = {}
    for i, row in enumerate(rows):
        if "summary" in row:
            keys[i] = len(keys)
    return rows, keys


# Reasons set by `scan`, before any callee is consulted. A function with one
# of these fails on its own; callers inherit "callee without summary".
ROOT_CAUSES = {"unsupported control flow", "unmodeled counter update",
               "rule is not a counter action"}


def blockers(rows):
    """Root-cause blockers, largest blast radius first.

    Each entry names a defined function which fails on its own, with its
    reason and the number of defined functions left without a summary
    because they reach it through resolved calls. Choice rows for linked
    names and functions that already have a summary are not blockers and
    are not counted as affected.
    """
    def reaches(start, target, seen):
        if start == target:
            return True
        if start in seen:
            return False
        seen.add(start)
        return any(kind == "call" and reaches(j, target, seen)
                   for block in rows[start]["blocks"] or []
                   for kind, j in block["acts"])

    found = []
    for i, row in enumerate(rows):
        if row["unit"] == "*" or "summary" in row or row.get("reason") not in ROOT_CAUSES:
            continue
        affected = sum(1 for j, other in enumerate(rows)
                       if j != i and other["unit"] != "*" and "summary" not in other
                       and reaches(j, i, set()))
        found.append(dict(unit=row["unit"], name=row["name"], reason=row["reason"],
                          affected=affected))
    found.sort(key=lambda b: (-b["affected"], b["unit"], b["name"]))
    return found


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
                    help="counter bits that are flags, in addition to the pack's "
                         "[flag_masks]; and/or confined to them is no change")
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
    certified = [rows[i] for i in keys if rows[i]["unit"] != "*"]
    defined = [r for r in rows if r["unit"] != "*"]
    active = [r for r in certified if r["active"]]
    # A root is accepted only when one defined row carries it and its summary
    # requires nothing, so the replay can apply `sound` from counter zero.
    by_name = {name: [r for r in defined if r["name"] == name] for name in args.root}
    rejected = sorted(name for name, rs in by_name.items()
                      if len(rs) != 1 or "summary" not in rs[0] or rs[0]["summary"][0] != 0)
    accepted = {name: keys[next(i for i, r in enumerate(rows) if r is by_name[name][0])]
                for name in by_name if name not in rejected}
    args.out_dir.mkdir(parents=True, exist_ok=True)
    source = args.out_dir / "ResourceReplay.lean"
    unbounded = [i for i, r in enumerate(rows) if "net" in r]
    source.write_text(render(rows, keys, accepted, closure(rows, unbounded)))
    if not args.propose_only:
        subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true",
                        str(source.resolve())], cwd=ROOT, check=True)
    net = [rows[i] for i in unbounded if rows[i]["unit"] != "*"]
    by_kind = Counter(kind for r in certified for kind in r["assumptions"])
    active_by_kind = Counter(kind for r in active for kind in r["assumptions"])
    stats = dict(
        resource=resource, flag_mask=args.flag_mask, functions=len(defined), summarized=len(certified),
        split=sum("split" in r for r in certified),
        active=len(active), preserving=len(certified) - len(active),
        active_categories=dict(Counter(map(category, active))),
        without_assumed_callees=sum(not r["open"] for r in certified),
        interrupt_handlers=sum(handler(r) for r in certified),
        interrupt_handlers_without_assumed_callees=sum(
            handler(r) and not r["open"] for r in certified),
        active_without_assumed_callees=sum(not r["open"] for r in active),
        assumed_callees_by_kind=dict(sorted(by_kind.items())),
        active_assumed_callees_by_kind=dict(sorted(active_by_kind.items())),
        largest_assumed_premise=max(
            ((kind, count) for kind, count in by_kind.items()), key=lambda kv: (kv[1], kv[0]),
            default=None),
        unsummarized=dict(Counter(r["reason"] for r in defined if "summary" not in r)),
        unsummarized_blockers=blockers(rows),
        net_only=len(net),
        net_only_categories=dict(Counter(
            category(dict(summary=r["net"])) for r in net if r["active"])),
        rejected_roots=rejected, replayed=not args.propose_only)
    if args.json:
        listing = [dict(key=k, unit=rows[i]["unit"], name=rows[i]["name"],
                        req=rows[i]["summary"][0], peak=rows[i]["summary"][1],
                        deltas=rows[i]["summary"][2], active=rows[i]["active"],
                        assumed_callees=rows[i]["open"], split="split" in rows[i],
                        assumptions=sorted(rows[i]["assumptions"]))
                   for i, k in keys.items() if rows[i]["unit"] != "*"]
        # Underflow freedom and net change only: these have no peak.
        unpeaked = [dict(unit=r["unit"], name=r["name"], req=r["net"][0], deltas=r["net"][2],
                         active=r["active"], assumed_callees=r["open"],
                         assumptions=sorted(r["assumptions"])) for r in net]
        args.json.write_text(json.dumps(
            dict(stats=stats, functions=listing, net_only=unpeaked), indent=1))
    print(json.dumps(stats))
    return 1 if rejected else 0


if __name__ == "__main__":
    sys.exit(main())
