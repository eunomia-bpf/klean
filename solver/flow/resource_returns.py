"""Counter summaries paired with the returned zero/nonzero class.

`resource_tx.py` records, per block, which values are branched on, returned,
copied by a transfer or receive a call result. This search pairs each net change
with the class of the returned value and Lean checks the proposal
(`Solver.Resource.Returns.check`). A value with an unknown class keeps both arms,
so `undef`, `poison` and `freeze` results carry no fact.
"""
import re

from scc_summary import tarjan

FALSE = ("false", "null", "zeroinitializer")


def constant(text):
    """Class of a literal operand, or None."""
    if text == "true" or text in FALSE:
        return text == "true"
    return int(text) != 0 if re.fullmatch(r"-?\d+", text) else None


def values(source, labels):
    """Per block: tracked values defined, outgoing transfers and returned value.

    A value is tracked if a branch or a return reads it, directly or through
    copies. `zext`, `sext`, `xor i1 x, true` and comparison with zero are read through
    to their operand, as they keep or negate its class.
    """
    alias = {}
    for _, block in source:
        for ins in block:
            if ins["op"] in ("zext", "sext"):
                alias[ins["result"]] = ins["v"], False
            elif ins["op"] == "xor" and ins["ty"] == "i1" and ins["rhs"] == "true":
                alias[ins["result"]] = ins["lhs"], True
            elif ins["op"] == "icmp" and ins["pred"] in ("eq", "ne") and ins["rhs"] in ("0", *FALSE):
                alias[ins["result"]] = ins["lhs"], ins["pred"] == "eq"

    def base(name):
        negate, seen = False, set()
        while name in alias and name not in seen:
            seen.add(name)
            name, flip = alias[name]
            negate ^= flip
        return name, negate

    phis, wanted = {}, []
    for _, block in source:
        for ins in block:
            if ins["op"] == "phi":
                phis[ins["result"]] = ins["incoming"]
            elif ins["op"] == "cbr":
                wanted.append(base(ins["cond"])[0])
            elif ins["op"] == "ret" and ins.get("v"):
                wanted.append(base(ins["v"])[0])
    tracked = set()
    while wanted:
        name = wanted.pop()
        if name.startswith("%") and name not in tracked:
            tracked.add(name)
            wanted += [base(v)[0] for v, _ in phis.get(name, [])]
    ids = {name: v for v, name in enumerate(sorted(tracked))}

    def read(operand):
        name, negate = base(operand)
        literal = constant(name)
        if literal is not None:
            return "const", literal != negate
        # A negated copy has no source form in the checker.
        return ("val", ids[name]) if name in ids and not negate else None

    out = []
    for b, (_, block) in enumerate(source):
        term = block[-1] if block else {}
        targets = [term[k] for k in ("target", "t", "f", "default") if k in term]
        targets += list(term.get("other", [])) + [dst for _, dst in term.get("cases", [])]
        succ = []
        for side, target in ([(s, term[s]) for s in ("t", "f")] if term.get("op") == "cbr"
                             else [(None, t) for t in dict.fromkeys(targets)]):
            j = labels.get(target.lstrip("%"))
            if j is None:
                continue  # The function is rejected for its control flow.
            cond = None
            if side:
                name, negate = base(term["cond"])
                if name in ids:
                    cond = ids[name], (side == "t") != negate
            moves = []
            for ins in source[j][1]:
                if ins["op"] == "phi" and ins["result"] in ids:
                    # An incoming label which names no block is the unnamed entry.
                    found = [v for v, pred in ins["incoming"] if labels.get(pred.lstrip("%"), 0) == b]
                    moves.append((ids[ins["result"]], read(found[0]) if len(set(found)) == 1 else None))
            succ.append((j, cond, moves))
        out.append(dict(
            defs=sorted(ids[i["result"]] for i in block
                        if i.get("result") in ids and i["op"] != "phi"),
            succ=succ,
            ret=(read(term["v"]) if term.get("v") else None) or ("any", None)
            if term.get("op") == "ret" else None,
            dests=[ids.get(i.get("result")) for i in block]))
    return out, ids


def known(facts, source):
    if source is None or source[0] == "any":
        return None
    return source[1] if source[0] == "const" else dict(facts).get(source[1])


def forget(values_, facts):
    return {(v, x) for v, x in facts if v not in values_}


def simplify(outs):
    """A change with an unknown class covers the same change with a known one."""
    return tuple(sorted(((d, c) for d, c in outs if c is None or (d, None) not in outs),
                        key=lambda o: (o[0], -1 if o[1] is None else int(o[1]))))


def live_values(blocks):
    """Values a later branch, return or transfer may read, per block entry."""
    live = []
    for block in blocks:
        used = {c[0] for _, c, _ in block["succ"] if c}
        used |= {s[1] for _, _, moves in block["succ"] for _, s in moves if s and s[0] == "val"}
        if block["ret"] and block["ret"][0] == "val":
            used.add(block["ret"][1])
        live.append(used)
    changed = True
    while changed:
        changed = False
        for block, used in zip(reversed(blocks), reversed(live)):
            more = set().union(*(live[j] for j, _, _ in block["succ"]), set()) - used
            if more:
                used |= more
                changed = True
    return live


def explore(blocks, summaries, limit):
    """Reachable (height, facts) states under the given callee summaries."""
    live = live_values(blocks)
    states = [set() for _ in blocks]
    states[0].add((0, frozenset()))
    todo = [(0, 0, frozenset())]
    low = high = 0
    outs = set()
    while todo:
        b, h, facts = todo.pop()
        block = blocks[b]
        now = {(h, facts)}
        for kind, arg, dest in block["acts"]:
            if kind == "call":
                req, peak, changes = summaries[arg]
            else:
                req, peak, changes = {"acq": (0, arg, ((arg, None),)),
                                      "rel": (arg, 0, ((-arg, None),)),
                                      "need": (1, 0, ((0, None),))}[kind]
            for x, _ in now:
                low, high = min(low, x - req), max(high, x + peak)
            after = set()
            for x, known_ in now:
                for d, cls in changes:
                    rest = known_
                    if dest is not None:
                        rest = frozenset(forget({dest}, known_)
                                         | ({(dest, cls)} if cls is not None else set()))
                    after.add((x + d, rest))
            now = after
            if len(now) > 4 * limit:
                return None
        for x, facts_ in now:
            high = max(high, x)
            if block["ret"]:
                outs.add((x, known(facts_, block["ret"])))
            leaving = forget(set(block["defs"]), facts_)
            for j, cond, moves in block["succ"]:
                if cond and (cond[0], not cond[1]) in leaving:
                    continue
                with_ = leaving | ({cond} if cond else set())
                moved = {(w, known(with_, s)) for w, s in moves if known(with_, s) is not None}
                entry = forget({w for w, _ in moves}, with_) | moved
                state = x, frozenset(f for f in entry if f[0] in live[j])
                if state not in states[j]:
                    if len(states[j]) >= 4 * limit:
                        return None
                    states[j].add(state)
                    todo.append((j, *state))
        if high - low > limit:
            return None
    return (-low, high, simplify(outs)), [sorted((x, sorted(f)) for x, f in s) for s in states]


def infer(blocks, limit):
    """`blocks` maps a function to its blocks. Returns those with a summary,
    as (summary, states). Callee components come first."""
    graph = {i: sorted({arg for b in bs for kind, arg, _ in b["acts"] if kind == "call"})
             for i, bs in blocks.items()}
    # Functions without blocks are still nodes, so their callers are rejected.
    for callees in list(graph.values()):
        for j in callees:
            graph.setdefault(j, [])
    solved, summaries = {}, {}
    for members in tarjan(graph):
        if any(i not in blocks for i in members) or any(
                j not in members and j not in summaries for i in members for j in graph[i]):
            continue
        summaries.update((i, (0, 0, ())) for i in members)
        states, ok = {}, False
        for _ in range(limit + 2):
            changed = False
            for i in members:
                found = explore(blocks[i], summaries, limit)
                if found is None:
                    break
                changed |= found[0] != summaries[i]
                summaries[i], states[i] = found
            else:
                if changed:
                    continue
                ok = True
            break
        for i in members:
            if ok:
                solved[i] = summaries[i], states[i]
            else:
                del summaries[i]
    return solved, graph


def projected(summary):
    return summary[0], summary[1], tuple(sorted({d for d, _ in summary[2]}))


def tighter(paired, plain):
    """Every caller satisfied by `plain` is satisfied by `paired`, and the
    pairing removes a requirement, height or net change."""
    new = projected(paired)
    return (new != plain and new[0] <= plain[0] and new[1] <= plain[1]
            and set(new[2]) <= set(plain[2]))


def handler(summary):
    """`Nested.Paired.balanced` on a paired summary."""
    return summary[0] == 0 and all(d == 0 for d, _ in summary[2])


def closure(roots, graph):
    found, todo = set(), list(roots)
    while todo:
        i = todo.pop()
        if i not in found:
            found.add(i)
            todo += graph[i]
    return sorted(found)


def boolean(x):
    return str(x).lower()


def option(x, show):
    return "none" if x is None else f"some {show(x)}"


def number(n):
    return str(n) if n >= 0 else f"({n})"


def source(s):
    if s is None or s[0] == "any":
        return ".any"
    return f".const {boolean(s[1])}" if s[0] == "const" else f".val {s[1]}"


def fact(f):
    return f"({f[0]}, {boolean(f[1])})"


def listed(items, show):
    return "[" + ", ".join(map(show, items)) + "]"


def render(blocks, solved, members):
    """A Lean module which checks the proposal for a callee-closed set."""
    keys = {i: k for k, i in enumerate(members)}

    def act(a):
        kind, arg, dest = a
        if kind == "call":
            return f".call {keys[arg]} ({option(dest, str)})"
        return ".need" if kind == "need" else f".{kind} {arg}"

    def edge(e):
        j, cond, moves = e
        copies = listed(moves, lambda m: f"({m[0]}, {source(m[1])})")
        return f"⟨{j}, {option(cond, fact)}, {copies}⟩"

    def block(b, states):
        at = listed(states, lambda s: f"({number(s[0])}, {listed(s[1], fact)})")
        ret = option(b["ret"], lambda s: f"({source(s)})")
        return f"⟨{listed(b['acts'], act)}, {b['defs']}, {listed(b['succ'], edge)}, {ret}, {at}⟩"

    def function(i):
        (req, peak, outs), states = solved[i]
        changes = listed(outs, lambda o: f"⟨{number(o[0])}, {option(o[1], boolean)}⟩")
        return (f"⟨⟨{req}, {peak}, {changes}⟩, "
                f"[{', '.join(map(block, blocks[i], states))}]⟩")

    starts = range(0, len(members), 32)
    parts = [f"def part{k} : Graph := [{', '.join(map(function, members[k:k + 32]))}]"
             for k in starts]
    graph = " ++ (".join(f"part{k}" for k in starts) + ")" * (len(starts) - 1)
    proofs = [f"theorem pass{k} : checkPart graph part{k} = true := by decide +kernel"
              for k in starts]
    proof = "pass" + str(starts[-1])
    for k in starts:
        found = [n for n, i in enumerate(members[k:k + 32], k) if handler(solved[i][0])
                 and blocks[i]]
        parts.append(f"def handlers{k} : List Nat := {found}")
        proofs.append(f"theorem admit{k} : handlers{k}.all (Paired.admits graph) = true := "
                      "by decide +kernel")
    handlers = " ++ (".join(f"handlers{k}" for k in starts) + ")" * (len(starts) - 1)
    admitted = f"admit{starts[-1]}"
    for k in reversed(starts[:-1]):
        admitted = f"(Paired.admitsAppend admit{k} {admitted})"
    for k in reversed(starts[:-1]):
        proof = f"(combine pass{k} {proof})"
    return "\n".join(["""import Solver.Resource.Nested
import Solver.AxiomGate
open Solver.Resource.Returns
open Solver.Resource.Nested (Steps Safe Paired.admits Paired.admitsAppend Paired.machine Paired.Handler)
set_option maxRecDepth 100000
set_option maxHeartbeats 0""", *parts, f"def graph : Graph := {graph}", *proofs,
        f"theorem checked : check graph = true := {proof}",
        "theorem replay (f : Nat) : Verified graph f := verified checked f",
        f"def handlers : List Nat := {handlers}",
        f"theorem admitted : handlers.all (Paired.admits graph) = true := {admitted}", """
theorem handlersStart (g : Nat) (m : g ∈ handlers) : ∃ G B, Paired.Handler graph g G B :=
  Solver.Resource.Nested.Paired.admits_handler (List.all_eq_true.mp admitted g m)

/- Which functions a machine starts as handlers is the premise `allowed`. -/
theorem nestedReplay (allowed : Nat → Prop) (f c₀ : Nat) (F : Fn) (B : Block)
    (found : graph[f]? = some F) (first : F.blocks[0]? = some B) (req : F.sum.req ≤ c₀) (ρ : Val)
    (k : List State)
    (run : Steps (Paired.machine graph checked allowed) [initial f B c₀ ρ] k) :
    Safe (Paired.machine graph checked allowed) (initial f B c₀ ρ) (c₀ + F.sum.peak)
      (Solver.Resource.Returns.Safe F.sum c₀) k :=
  Solver.Resource.Nested.Paired.sound checked found first req run

run_meta do
  for name in [``replay, ``handlersStart, ``nestedReplay] do
    unless Klean.constantOk (← Lean.getEnv) name do
      throwError "paired resource summary audit failed: {name}"
"""])
