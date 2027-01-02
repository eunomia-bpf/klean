"""Sparse forward search. Only audited, empty-ledger SSA certificates get receipts."""
from collections import Counter, deque
from dataclasses import dataclass
from hashlib import sha256
from io import StringIO
import json
import os
import re
import subprocess

import cache
import reduced_product
import scc_summary
from summary import extract

TERMS = {"br", "cbr", "switch", "ret", "unreachable"}
BINARY = {"add", "sub", "mul", "and", "or", "xor", "icmp"}
CAST = {"zext", "sext", "trunc", "inttoptr", "ptrtoint"}
TITLES = ("Dispatch", "DefinedStores", "AccessOrder", "StepBound")
HEADER = "import Solver.Certificate.InductiveBound\n" + reduced_product.HEADER


def edges(term):
    return set(reduced_product.successors(term))


def known(words, value):
    return value in words or (value and not value.startswith("%") and
                              extract.lean_val(value) not in
                              ("Val.undef", "Val.poison", extract.UNSUPPORTED, extract.UNSIZED))


def produces(words, ins):
    op = ins["op"]
    if op == "freeze":
        return True
    if any(ins.get("flags", {}).values()):
        return False
    if op in BINARY:
        fields = ("lhs", "rhs")
    elif op in CAST:
        fields = ("v",)
    elif op == "select":
        fields = ("cond", "t", "f")
    else:
        return False
    return all(known(words, ins[k]) for k in fields)


@dataclass(frozen=True)
class State:
    words: frozenset
    written: bool = False

    def join(self, other):
        # A register must be defined on every edge. A write on any
        # predecessor makes a following read unsafe for this projection.
        return State(self.words & other.words, self.written or other.written)

    def advance(self, body):
        words = set(self.words)
        written = self.written
        ordered = True
        for ins in body[:-1]:
            if ins["op"] == "store":
                written = True
            if ins["op"] == "load" and written:
                ordered = False
            if name := ins.get("result"):
                good = produces(words, ins)
                words.discard(name)
                if good:
                    words.add(name)
        return State(frozenset(words), written), ordered


def intrinsic(ins):
    """Propose only direct scalar calls handled internally by Klean.Llvm.scalarCall."""
    if ins["op"] != "call" or ins.get("indirect") or "checked" in ins:
        return False
    match = re.fullmatch(r"llvm\.(fshl|fshr|umin|umax|smin|smax|abs|uadd\.sat|usub\.sat|sadd\.sat|ssub\.sat|ctlz|cttz|ctpop|bitreverse|bswap)\.i([1-9][0-9]*)",
                         ins.get("callee") or "")
    return match is not None and (match[1] != "bswap" or int(match[2]) % 16 == 0)


def store_definitions(fn):
    """Keep only word-producing candidates for the store checkers."""
    ops = BINARY | CAST | {"select", "freeze", "gep"}
    return [ins for _, _, ins in extract.instructions(fn) if ins.get("result") and
            (ins["op"] in ops or (intrinsic(ins) and
                                  reduced_product.TOTAL_INTRINSIC.fullmatch(ins["callee"])))]


def store_sources(initial, definitions):
    """Close over definitions in any block order. These facts are not
    Dispatch cutpoints. Lean checks every binding of each proposed key."""
    keys = set(initial)
    while True:
        size = len(keys)
        for ins in definitions:
            if ins["result"] in keys:
                continue
            if ins["op"] == "gep":
                defined = known(keys, ins["base"]) and all(known(keys, v) for _, v in ins["steps"])
            elif ins["op"] == "call":
                # Only word-preserving internal calls enter store_definitions.
                defined = all(known(keys, arg) for arg in ins["args"])
            else:
                defined = produces(keys, ins)
            if defined:
                keys.add(ins["result"])
        if len(keys) == size:
            return keys


def solve(fn, *, loop_visits=0, calls=False):
    """With calls, only a ranked StepBound is proposed, for the returning-call machine."""
    blocks = dict(fn["blocks"])
    if "entry" not in blocks or len(blocks) != len(fn["blocks"]):
        return {}
    graph, lengths = {}, {}
    ops = Counter()
    stores = []
    for b, body in blocks.items():
        if not body or body[-1]["op"] not in TERMS:
            return {}
        for ins in body[:-1]:
            op = ins["op"]
            if op in TERMS or op in {"invoke", "extram", "callbr"} | (set() if calls else {"call_asm"}):
                return {}
            if op == "call":
                if "checked" in ins:
                    ops["checked"] += 1
                elif not intrinsic(ins) and not calls:
                    return {}
            ops[op] += 1
            if op == "store":
                match = re.match(r"store (?:volatile )?(?:i\d+|ptr) ([-%@\w.$]+), ptr ", ins["raw"])
                stores.append(match[1] if match else None)
        term = body[-1]
        ops[term["op"]] += 1
        graph[b] = edges(term)
        if not graph[b] <= blocks.keys():
            return {}
        narrow = (term["op"] == "switch" and term["v"].startswith("%")
                  and int(term["ty"][1:]) < 64)
        lengths[b] = len(body) + int(narrow)

    entry = State(frozenset(v for v in fn["pnames"] if v.startswith("%")))
    incoming = {"entry": entry}
    pending = deque(incoming)
    while pending:
        b = pending.popleft()
        out, _ = incoming[b].advance(blocks[b])
        for dest in graph[b]:
            old = incoming.get(dest)
            new = old.join(out) if old else out
            if new != old:
                incoming[dest] = new
                pending.append(dest)
    # The static checkers inspect even unreachable blocks. The path
    # checker starts at entry and checks each feasible visit instead.
    if incoming.keys() != blocks.keys():
        return {"StepBound": {"visits": loop_visits}} if loop_visits else {}
    selectors, ordered = True, True
    sources = set(entry.words)
    for b, body in blocks.items():
        out, ok = incoming[b].advance(body)
        ordered &= ok
        sources.update(out.words)
        term = body[-1]
        if term["op"] in ("cbr", "switch"):
            selectors &= bool(known(out.words, term.get("cond", term.get("v"))))

    plans = {}
    if calls:
        # The row checkers read no facts about call results.
        cfg = [(b, lengths[b], graph[b]) for b in blocks]
        if scc_summary.rank_blocks(cfg, [], {}):
            return {}
        ranked = inductive_bound(fn, blocks, graph)
        plan = ranked[0] if ranked else linear_bound(fn, blocks, graph)
        return {"StepBound": plan} if plan else {}
    if not ops["call"] and selectors and (ops["cbr"] or ops["switch"]) and not ops["unreachable"]:
        plans["Dispatch"] = [(b, sorted(v[1:] for v in incoming[b].words))
                             for b in blocks if incoming[b].words]
    if not ops["call"] and stores:
        if ops["gep"] and not all(known(sources, v) for v in stores):
            sources = store_sources(sources, store_definitions(fn))
        if all(known(sources, v) for v in stores):
            plans["DefinedStores"] = sorted(v[1:] for v in sources)
    # Scalar calls preserve the write phase. Keep checked arithmetic out of this search.
    if not ops["checked"] and stores and ops["load"] and ordered:
        plans["AccessOrder"] = sorted(b for b in blocks if incoming[b].written)

    # Reuse sink-first ranking for acyclic graphs and the residual graph after induction.
    cfg = [(b, lengths[b], graph[b]) for b in blocks]
    if bound := scc_summary.rank_blocks(cfg, [], {}):
        plans["StepBound"] = bound
    elif ranked := inductive_bound(fn, blocks, graph):
        plans["StepBound"], cuts = ranked
        # Reuse the same fixed point when its weaker entry assumptions
        # also suffice for Dispatch. Otherwise search with the full arity.
        if "Dispatch" not in plans and all(
                reduced_product.transfer(blocks[label], pred, fn.get("entry_slot"), env, {},
                                         check=True) is not None
                for (pred, label), env in cuts.items()):
            plans["Dispatch"] = {"cuts": reduced_product.certificate(cuts)}
    elif linear := linear_bound(fn, blocks, graph):
        plans["StepBound"] = linear
    elif loop_visits:
        plans["StepBound"] = {"visits": loop_visits}
    return plans


def induction_variables(label, body, slot):
    """Find a phi fed by a contracting unsigned recurrence on the latch."""
    if body[-1]["op"] != "cbr":
        return
    definitions = {i["result"]: i for i in body if i.get("result")}
    for phi in body:
        if phi["op"] != "phi":
            break
        key = reduced_product.incoming(phi, label, slot)
        update = definitions.get(key, {})
        if (update.get("op") not in ("lshr", "udiv") or update["lhs"] != phi["result"]
                or not update["rhs"].isdigit()):
            continue
        if int(update["rhs"]) >= (1 if update["op"] == "lshr" else 2):
            yield key


def split_points(label, body, slot, env, key):
    """Tighten the upper endpoint until the guard excludes the latch.
    Each nonterminal interval must contract. No path or trip-count fuel."""
    span = env.get(key)
    points = []
    while span and span.hi is not None:
        snapshot = {**env, key: span}
        edges = reduced_product.transfer(body, label, slot, snapshot, {})
        incoming = []
        for taken, (dst, out) in zip((True, False), edges, strict=True):
            if dst != label:
                continue
            guard = reduced_product.read(out, body[-1]["cond"], 1)
            if guard and guard.lo == guard.hi and bool(guard.lo) != taken:
                continue
            if key not in out or out[key].hi is None:
                return None
            incoming.append(out[key].hi)
        if not incoming:
            return points
        hi = max(incoming)
        if not span.lo <= hi < span.hi:
            return None
        points.append(hi + 1)
        span = reduced_product.Span(span.lo, hi)


def inductive_bound(fn, blocks, graph):
    """One indexed row per incoming edge. Rank the residual DAG with
    the same cost calculation as static StepBound, paying once per band."""
    slot = fn.get("entry_slot")
    loops = {}
    for label, body in blocks.items():
        if body[-1]["op"] == "switch":
            return None
        if label in graph[label]:
            keys = list(induction_variables(label, body, slot))
            if not keys:
                return None
            loops[label] = keys
    if not loops:
        return None

    # Unlike selector safety the step contract allows short argument lists.
    first = blocks["entry"][0]
    strict = (first["op"] in reduced_product.SCALAR | {"icmp", "trunc"}
              and first.get("lhs", first.get("v", "")).startswith("%"))
    cuts = reduced_product.infer(fn, selectors=False, parameters=fn["pnames"][:1] if strict else ())
    if not cuts:
        return None
    ranks = {}
    for label, keys in loops.items():
        for key in keys:
            points = split_points(label, blocks[label], slot, cuts[label, label], key)
            if points is not None:
                ranks[label, label] = (key[1:], points)
                break
        else:
            return None

    ids = {edge: i for i, edge in enumerate(cuts)}
    cfg, links, costs = [], {}, {}
    for edge in cuts:
        pred, label = edge
        body = blocks[label]
        targets = [(label, dst) for dst in reduced_product.successors(body[-1])]
        links[edge] = [ids[t] for t in targets]
        costs[edge] = len(body) * (1 + len(ranks[edge][1]) if edge in ranks else 1)
        cfg.append(("entry" if not pred else edge, costs[edge], {t for t in targets if t != edge}))
    result = scc_summary.rank_blocks(cfg, [], {})
    if not result:
        return None
    credits, limit = result
    credit = dict(credits)
    rows = []
    for edge, env in cuts.items():
        pred, label = edge
        cut = reduced_product.cutpoint(pred, label, env)
        total = costs[edge] + credit.get("entry" if not pred else edge, 0)
        yes, no = (links[edge] + [0, 0])[:2]
        rank = "none"
        if edge in ranks:
            key, points = ranks[edge]
            rank = f"some ({json.dumps(key)}, {points})"
        rows.append(f"⟨{cut}, {total}, {yes}, {no}, {rank}⟩")
    return dict(limit=limit, rows="#[" + ", ".join(rows) + "]", induction=len(ranks)), cuts


@dataclass(frozen=True)
class CounterLoop:
    header: str
    latch: str
    phi: str
    result: str
    bits: int
    floor: int
    update: int
    scale: int


def counter_loop(component, blocks, graph, slot):
    """Cut a single guarded latch. Every other intra-component path
    must be acyclic, so a full traversal costs at most the sum of sizes."""
    members = set(component)
    scale = sum(len(blocks[b]) for b in component)
    for latch in component:
        body = blocks[latch]
        if len(body) < 3 or body[-1]["op"] != "cbr":
            continue
        test, term = body[-2:]
        if test["op"] != "icmp" or test["result"] != term["cond"]:
            continue
        targets = reduced_product.successors(term)
        if sum(dst in members for dst in targets) != 1:
            continue
        side = targets[0] in members
        header = targets[0 if side else 1]
        if any(b != latch and header in graph[b] for b in members):
            continue
        for pos, update in enumerate(body[:-2]):
            if update["op"] not in ("add", "sub") or update["result"] != test["lhs"]:
                continue
            floor = reduced_product.counter_floor(update, test, side)
            if floor is None:
                continue
            for phi in blocks[header]:
                if phi["op"] != "phi":
                    break
                if (phi["result"] == update["lhs"] and
                        reduced_product.incoming(phi, latch, slot) == update["result"]):
                    return CounterLoop(header, latch, phi["result"][1:], update["result"][1:],
                                       int(update["ty"][1:]), floor, pos, scale)


def linear_bound(fn, blocks, graph):
    """Price each incoming edge in reverse topological order. Before the
    first checked latch there is no assumption about argument arity, the
    initial counter, or a memory response. The two phases share exits."""
    if any(body[-1]["op"] == "switch" for body in blocks.values()):
        return None
    loops, exits = {}, {}
    for component in scc_summary.tarjan(graph):
        if len(component) == 1 and component[0] not in graph[component[0]]:
            continue
        loop = counter_loop(component, blocks, graph, fn.get("entry_slot"))
        if loop is None:
            return None
        loops.update(dict.fromkeys(component, loop))
        exits[loop.latch] = {(b, dst, False) for b in component for dst in graph[b]
                             if loops.get(dst) != loop}
    if not loops:
        return None

    # Rows are indexed by incoming edge and whether the latch has been
    # crossed. Only a strict transition may refer back to an unpaid row.
    start = ("", "entry", False)
    ids = {start: 0}
    pending = deque([start])
    links, deps, incoming = {}, {}, {}
    while pending:
        edge = pending.popleft()
        _, label, active = edge
        loop = loops.get(label)
        links[edge], deps[edge] = [], set()
        for dst in reduced_product.successors(blocks[label][-1]):
            back = loop and (label, dst) == (loop.latch, loop.header)
            target = (label, dst, bool(back or (active and loops.get(dst) == loop)))
            if target not in ids:
                ids[target] = len(ids)
                pending.append(target)
            links[edge].append(ids[target])
            if not (active and back):
                deps[edge].add(target)
        # The latch reserves enough for the largest exit anywhere in
        # its component, including an early exit from a different arm.
        if active and label in exits:
            deps[edge].update(exits[label])
    for edge in ids:
        for target in deps[edge]:
            incoming.setdefault(target, []).append(edge)

    ready = deque(edge for edge in ids if not deps[edge])
    rows = [None] * len(ids)
    base, peak = {}, {}
    while ready:
        edge = ready.popleft()
        pred, label, active = edge
        loop = loops[label] if active else None
        cost = len(blocks[label]) + base.get(edge, 0)
        key, bits, floor, update, scale = "", 0, 0, 0, 0
        if loop:
            key = loop.result if label == loop.header else loop.phi
            bits, floor, update, scale = loop.bits, loop.floor, loop.update, loop.scale
        peak[edge] = cost + (scale << bits)
        yes, no = (links[edge] + [0, 0])[:2]
        args = (pred, label, cost, scale, key, bits, floor, update, yes, no)
        rows[ids[edge]] = "⟨" + ", ".join(map(json.dumps, args)) + "⟩"
        for src in incoming.get(edge, ()):
            carry = loop and src[2] and loops[src[1]] == loop
            base[src] = max(base.get(src, 0), cost if carry else peak[edge])
            deps[src].remove(edge)
            if not deps[src]:
                ready.append(src)
    if None in rows:
        return None
    return dict(limit=peak[start], rows="#[" + ", ".join(rows) + "]",
                induction=len(exits), ranking="linear")


def pairs(rows):
    return "[" + ", ".join(f"({json.dumps(b)}, {json.dumps(v)})" for b, v in rows) + "]"


def statement(i, fn, key, plan, *, returns=False):
    ns = "Solver.EndToEnd." + key
    prop, proof, args = "Verified", "verified", ""
    if key == "Dispatch":
        if isinstance(plan, dict):
            return (f"theorem cert_{i} : {ns}.Verified {fn} false := "
                    f"Klean.Llvm.Reduced.verified (cs := {plan['cuts']}) (by decide +kernel)\n")
        args, proof = " false", f"verified (facts := {pairs(plan)})"
    elif key == "DefinedStores":
        args = f" {{ keys := {json.dumps(plan)}, loads := false }}"
    elif key == "AccessOrder":
        proof = f"verified (m := {json.dumps(plan)})"
    elif key == "StepBound" and isinstance(plan, dict):
        ns = "Solver.Certificate.LoopBound"
        args = f" {plan['limit']}"
        prop, theorem = (("VerifiedReturning", "verifiedReturning") if returns
                         else ("Verified", "verified"))
        if plan.get("ranking") == "linear":
            return (f"theorem cert_{i} : {ns}.{prop} {fn}{args} := "
                    f"Solver.Certificate.InductiveBound.Linear.{theorem} (a := {plan['rows']}) "
                    "(by decide +kernel)\n")
        if "rows" in plan:
            return (f"theorem cert_{i} : {ns}.{prop} {fn}{args} := "
                    f"Solver.Certificate.InductiveBound.{theorem} (rows := {plan['rows']}) "
                    "(by decide +kernel)\n")
        proof = f"verified (fuel := {plan['visits']})"
    else:
        ns, prop, proof = "Solver.Certificate.Cutpoint", "Ranked", "ranked"
        args = f" {pairs(plan[0])} {plan[1]}"
    return f"theorem cert_{i} : {ns}.{prop} {fn}{args} := {ns}.{proof} (by decide +kernel)\n"


def search(fn, *, loop_visits=0):
    plans = solve(fn, loop_visits=loop_visits)
    # A join can lose the predecessor required to interpret a parallel
    # phi copy. Retry those selectors with per-edge word intervals.
    if "Dispatch" not in plans and any(
            body and body[-1]["op"] in ("cbr", "switch") for _, body in fn["blocks"]):
        cuts = reduced_product.infer(fn)
        if cuts is not None:
            plans["Dispatch"] = {"cuts": reduced_product.certificate(cuts)}
    return plans


def candidates(work, build, counts, loop_visits=0, *, step_only=False):
    for unit, path in cache.inputs(work, build):
        for fn in extract.iter_functions(path.read_text()):
            counts["total"] += 1
            if step_only:
                step = solve(fn, loop_visits=loop_visits).get("StepBound")
                plans = {"StepBound": step} if step else {}
            else:
                plans = search(fn, loop_visits=loop_visits)
            if not plans:
                continue
            stream = StringIO()
            extract.emit_lean_fn(stream, fn)
            definition, sep, _ = stream.getvalue().partition("\ndef asmSites_")
            if not sep or "Instr.extram" in definition or extract.UNSUPPORTED in definition:
                continue
            if "Val.undef" in definition:
                # Dispatch checks the actual selector operands. Unrelated
                # undef values cannot contribute a concrete word to it.
                plans = {k: v for k, v in plans.items() if k in ("StepBound", "Dispatch")}
                if not plans:
                    continue
            yield definition, dict(unit=unit, name=fn["name"], plans=plans,
                                   ssa_sha256=sha256(definition.encode()).hexdigest())


def loop_bounds(batch):
    """Evaluate all pending walks together. Only the later proof earns credit."""
    code = ["import Lean\n", HEADER]
    pending = []
    for i, (definition, row) in enumerate(batch):
        plan = row["plans"].get("StepBound")
        if not isinstance(plan, dict) or "visits" not in plan:
            continue
        pending.append(row["plans"])
        name = f"Input{i}.fn_{extract.lean_symbol(row['name'])}"
        code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n"
                    f"#eval IO.println (Lean.toJson (Solver.Certificate.LoopBound.bound "
                    f"{name} {plan['visits']})).compress\n")
    if not pending:
        return batch
    result = subprocess.run(["lean", "-j1", f"-M{cache.MEMORY_MIB}", "--stdin"],
                            input="".join(code), text=True, capture_output=True, cwd=cache.ROOT,
                            env=dict(os.environ, LEAN_PATH=str(cache.LIB)))
    if result.returncode:
        raise ValueError("loop search failed:\n" + result.stdout + result.stderr)
    for plans, line in zip(pending, result.stdout.splitlines(), strict=True):
        limit = json.loads(line)
        if limit is None:
            del plans["StepBound"]
        elif type(limit) is int and limit > 0:
            plans["StepBound"]["limit"] = limit
        else:
            raise ValueError(f"invalid loop bound: {line}")
    return [(definition, row) for definition, row in batch if row["plans"]]


def replay(work, build, output, *, loop_visits=None, step_only=False):
    if loop_visits is None:
        loop_visits = 384
    counts = Counter()
    receipts = output.with_suffix(".jsonl")
    if output == receipts:
        raise ValueError("use a .json report path")
    items = candidates(work, build, counts, loop_visits, step_only=step_only)
    with receipts.open("w") as stream:
        for chunk in cache.shards(items, 32):
            batch = loop_bounds(chunk)
            if not batch:
                continue
            code = [HEADER]
            n = 0
            for i, (definition, row) in enumerate(batch):
                code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n")
                name = f"Input{i}.fn_{extract.lean_symbol(row['name'])}"
                for key, plan in row["plans"].items():
                    code.append(statement(n, name, key, plan))
                    n += 1
            cache.run_lean("".join(code), n, cache.MEMORY_MIB)
            for _, row in batch:
                counts.update(row["plans"].keys())
                print(json.dumps(row, sort_keys=True), file=stream)
    if not counts["total"]:
        raise ValueError("no SSA definitions in snapshot")
    result = {k: dict(Extracted=counts["total"], LocallyCertified=counts[k],
                      ConditionallyMachineVerified=counts[k], ClosedForProperty=counts[k])
              for k in (("StepBound",) if step_only else TITLES)}
    output.write_text(json.dumps(result, indent=2) + "\n")
    return result
