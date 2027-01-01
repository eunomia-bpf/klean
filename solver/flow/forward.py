"""Sparse forward search. Only audited, empty-ledger SSA certificates get receipts."""
from collections import Counter, deque
from dataclasses import dataclass
from hashlib import sha256
from io import StringIO
import json
import re

import cache
import reduced_product
from summary import extract

TERMS = {"br", "cbr", "switch", "ret", "unreachable"}
BINARY = {"add", "sub", "mul", "and", "or", "xor", "icmp"}
CAST = {"zext", "sext", "trunc", "inttoptr", "ptrtoint"}
TITLES = ("Dispatch", "DefinedStores", "AccessOrder", "StepBound")


def edges(term):
    names = [term[k] for k in ("target", "t", "f", "default") if k in term]
    names.extend(dst for _, dst in term.get("cases", []))
    return {dst.removeprefix("%") for dst in names}


def known(words, value):
    return value in words or (value and not value.startswith("%") and
                              extract.lean_val(value) not in ("Val.undef", "Val.poison"))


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
    match = re.fullmatch(r"llvm\.(fshl|fshr|umin|umax|smin|smax|abs|ctlz|cttz|ctpop|bitreverse|bswap)\.i([1-9][0-9]*)",
                         ins.get("callee") or "")
    return match is not None and (match[1] != "bswap" or int(match[2]) % 16 == 0)


def solve(fn):
    blocks = dict(fn["blocks"])
    if "entry" not in blocks or len(blocks) != len(fn["blocks"]):
        return {}
    graph, pred, lengths = {}, {b: set() for b in blocks}, {}
    ops = Counter()
    stores = []
    for b, body in blocks.items():
        if not body or body[-1]["op"] not in TERMS:
            return {}
        for ins in body[:-1]:
            op = ins["op"]
            if op in TERMS or op in {"invoke", "extram", "callbr", "call_asm"}:
                return {}
            if op == "call":
                if "checked" in ins:
                    ops["checked"] += 1
                elif not intrinsic(ins):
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
        for dest in graph[b]:
            pred[dest].add(b)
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
    # The reflective checkers inspect even unreachable blocks.
    if incoming.keys() != blocks.keys():
        return {}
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
    if not ops["call"] and selectors and (ops["cbr"] or ops["switch"]) and not ops["unreachable"]:
        plans["Dispatch"] = [(b, sorted(v[1:] for v in incoming[b].words))
                             for b in blocks if incoming[b].words]
    if not ops["call"] and stores and all(known(sources, v) for v in stores):
        plans["DefinedStores"] = sorted(v[1:] for v in sources)
    # Scalar calls preserve the write phase. Keep checked arithmetic out of this search.
    if not ops["checked"] and stores and ops["load"] and ordered:
        plans["AccessOrder"] = sorted(b for b in blocks if incoming[b].written)

    # Sink-first ranking. Never extrapolate a bound through an unranked cycle.
    remaining = {b: len(graph[b]) for b in blocks}
    pending = deque(b for b in blocks if not remaining[b])
    cost = {}
    while pending:
        b = pending.popleft()
        cost[b] = lengths[b] + max((cost[t] for t in graph[b]), default=0)
        for source in pred[b]:
            remaining[source] -= 1
            if not remaining[source]:
                pending.append(source)
    if len(cost) == len(blocks):
        plans["StepBound"] = ([(b, cost[b] - lengths[b]) for b in blocks if graph[b]], cost["entry"])
    return plans


def pairs(rows):
    return "[" + ", ".join(f"({json.dumps(b)}, {json.dumps(v)})" for b, v in rows) + "]"


def statement(i, fn, key, plan):
    ns = "Solver.EndToEnd." + key
    prop, proof, args = "Verified", "verified", ""
    if isinstance(plan, dict) and key in ("DefinedStores", "AccessOrder"):
        defined = key == "DefinedStores" or plan.get("shared", False)
        order = key == "AccessOrder"
        policy = reduced_product.Effects(defined, False, plan.get("marked"))
        goals = []
        if defined:
            goals.append(f"Solver.EndToEnd.DefinedStores.Verified {fn} ⟨[], false⟩")
        if order:
            goals.append(f"Solver.EndToEnd.AccessOrder.Verified {fn}")
        proof = "⟨h.1 rfl, h.2 rfl⟩" if defined and order else ("h.1 rfl" if defined else "h.2 rfl")
        return (f"theorem cert_{i} : {' ∧ '.join(goals)} := by\n"
                f"  have h := Klean.Llvm.Reduced.localContracts (fn := {fn}) "
                f"(cuts := {plan['cuts']}) (pol := {policy.policy()}) (by decide +kernel)\n"
                f"  exact {proof}\n")
    if key == "Dispatch":
        if isinstance(plan, dict):
            return (f"theorem cert_{i} : {ns}.Verified {fn} false := "
                    f"Klean.Llvm.Reduced.verified (cs := {plan['cuts']}) (by decide +kernel)\n")
        args, proof = " false", f"verified (facts := {pairs(plan)})"
    elif key == "DefinedStores":
        args = f" {{ keys := {json.dumps(plan)}, loads := false }}"
    elif key == "AccessOrder":
        proof = f"verified (m := {json.dumps(plan)})"
    else:
        ns, prop, proof = "Solver.Certificate.Cutpoint", "Ranked", "ranked"
        args = f" {pairs(plan[0])} {plan[1]}"
    return f"theorem cert_{i} : {ns}.{prop} {fn}{args} := {ns}.{proof} (by decide +kernel)\n"


def memory_plans(fn, plans):
    ops = {ins["op"] for _, _, ins in extract.instructions(fn)}
    defined = "DefinedStores" not in plans
    order = "AccessOrder" not in plans and "load" in ops
    if "store" not in ops or "call_asm" in ops or not (defined or order):
        return
    if any(ins["op"] == "call" and not intrinsic(ins)
           for _, _, ins in extract.instructions(fn)):
        return
    # Entry in both original contracts permits a short argument list.
    cuts = reduced_product.infer(fn, selectors=False, parameters=False)
    if cuts is None:
        return
    effects = reduced_product.effects(fn, cuts, {})
    defined = defined and effects.defined
    marked = effects.marked if order or defined else None
    if defined or marked is not None:
        cert = reduced_product.certificate(cuts)
        if defined:
            plans["DefinedStores"] = {"cuts": cert}
        if marked is not None:
            plans["AccessOrder"] = {"cuts": cert, "marked": marked, "shared": defined}


def search(fn):
    plans = solve(fn)
    memory_plans(fn, plans)
    # A join can lose the predecessor required to interpret a parallel
    # phi copy. Retry those selectors with per-edge word intervals.
    if "Dispatch" not in plans and any(
            body and body[-1]["op"] in ("cbr", "switch") for _, body in fn["blocks"]):
        cuts = reduced_product.infer(fn)
        if cuts is not None:
            plans["Dispatch"] = {"cuts": reduced_product.certificate(cuts)}
    return plans


def candidates(work, build, counts):
    for unit, path in cache.inputs(work, build):
        for fn in extract.iter_functions(path.read_text()):
            counts["total"] += 1
            if not (plans := search(fn)):
                continue
            stream = StringIO()
            extract.emit_lean_fn(stream, fn)
            definition, sep, _ = stream.getvalue().partition("\ndef asmSites_")
            if not sep or "Instr.extram" in definition:
                continue
            if "Val.undef" in definition:
                # Dispatch checks the actual selector operands. Unrelated
                # undef values cannot contribute a concrete word to it.
                plans = {k: v for k, v in plans.items() if k in ("StepBound", "Dispatch")}
                if not plans:
                    continue
            yield definition, dict(unit=unit, name=fn["name"], plans=plans,
                                   ssa_sha256=sha256(definition.encode()).hexdigest())


def replay(work, build, output):
    counts = Counter()
    receipts = output.with_suffix(".jsonl")
    if output == receipts:
        raise ValueError("use a .json report path")
    with receipts.open("w") as stream:
        for batch in cache.shards(candidates(work, build, counts), 32):
            code = ["import Solver.Certificate.Cutpoint\n", reduced_product.HEADER]
            n = 0
            for i, (definition, row) in enumerate(batch):
                code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n")
                name = f"Input{i}.fn_{extract.lean_symbol(row['name'])}"
                for key, plan in row["plans"].items():
                    if key == "DefinedStores" and isinstance(plan, dict):
                        order = row["plans"].get("AccessOrder")
                        if isinstance(order, dict) and order.get("shared"):
                            continue  # localContracts proves both properties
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
              for k in TITLES}
    output.write_text(json.dumps(result, indent=2) + "\n")
    return result
