"""Untrusted invariant search for SSA selectors, return bounds and memory effects.

Each cutpoint is an incoming CFG edge. Absence from the edge map means
unreachable, absence from the register map means possibly poison. The
checker independently evaluates every instruction, guard, and successor.
"""
from collections import deque
from dataclasses import dataclass, replace
from hashlib import sha256
from io import StringIO
import json
import re
from pathlib import Path

import cache
import scc_summary
from summary import extract


@dataclass(frozen=True)
class Span:
    lo: int = 0
    hi: int | None = None

    def clip(self, width):
        return self if self.hi is not None and self.hi < 1 << width else Span(0, (1 << width) - 1)

    def may_ones(self):
        """Keep the common high bits and allow every lower bit to vary."""
        return self.lo | ((1 << (self.lo ^ self.hi).bit_length()) - 1)

    def signed(self, width):
        sign = 1 << (width - 1)
        if self.hi < sign:
            return self
        if self.lo >= sign:
            return Span(self.lo - 2 * sign, self.hi - 2 * sign)
        return Span(-2 * sign, 2 * sign)


WORD = Span()
TOTAL_INTRINSIC = re.compile(r"llvm\.(fsh[lr]|[us]m(?:in|ax)|ctpop|bitreverse|bswap)\.i([1-9]\d*)")
SCALAR = {"add", "sub", "mul", "and", "or", "xor", "shl", "ashr", "lshr",
          "udiv", "sdiv", "urem", "srem"}
SUPPORTED = SCALAR | {"phi", "icmp", "zext", "sext", "trunc", "freeze",
                      "select", "gep", "alloca", "load", "store", "call",
                      "call_asm", "extractvalue", "ptrtoint", "inttoptr",
                      "insertvalue", "extractelement", "insertelement",
                      "shufflevector", "bitcast", "fneg"}


def read(env, value, width):
    if value.startswith("%"):
        return env.get(value)
    if value.startswith("@"):
        return WORD
    if value in ("false", "null", "zeroinitializer"):
        return Span(0, 0)
    if value == "true":
        return Span(1, 1)
    if value.lstrip("-").isdigit():
        x = int(value) % (1 << width)
        return Span(x, x)
    return None


def binary(op, flags, width, left, right):
    a, b = left.clip(width), right.clip(width)
    if op == "and" and b.lo == b.hi:
        # Bits outside the possible-one mask vanish.
        return Span(0, min(a.hi, b.hi))
    if op == "or" and not (a.may_ones() & b.may_ones()) and a.hi + b.hi < 1 << width:
        return Span(a.lo + b.lo, a.hi + b.hi)
    sign = 1 << (width - 1)
    x, y = a.signed(width), b.signed(width)
    if op == "add" and a.hi + b.hi < 1 << width:
        if not flags.get("nsw") or (-sign <= x.lo + y.lo and x.hi + y.hi < sign):
            return Span(a.lo + b.lo, a.hi + b.hi)
    wrap = flags.get("nsw") or flags.get("nuw")
    if op == "sub" and (not flags.get("nuw") or b.hi <= a.lo):
        if not flags.get("nsw") or (-sign <= x.lo - y.hi and x.hi - y.lo < sign):
            return WORD
    if op == "add" and not flags.get("nuw") and -sign <= x.lo + y.lo and x.hi + y.hi < sign:
        return WORD
    if op in ("udiv", "urem") and b.lo > 0 and (op == "urem" or not flags.get("exact")):
        return WORD
    if op in ("sdiv", "srem") and (op == "srem" or not flags.get("exact")):
        if (y.lo > 0 or y.hi < 0) and (y.hi < -1 or y.lo > -1 or x.lo > -sign):
            return WORD
    if op == "mul" or (op == "shl" and b.hi < width):
        upper = a.hi * (b.hi if op == "mul" else 1 << b.hi)
        if upper < 1 << width and (not flags.get("nsw") or
                (max(a.hi, upper) < sign and (op == "shl" or b.hi < sign))):
            return WORD
    if op in ("add", "sub", "mul") and not wrap:
        return WORD
    if op in ("and", "xor") or (op == "or" and not flags.get("disjoint")):
        return WORD
    if b.hi < width and ((op == "shl" and not wrap) or
                         (op in ("ashr", "lshr") and not flags.get("exact"))):
        return WORD
    return None


def incoming(ins, pred, slot):
    for value, label in ins["incoming"]:
        if ("entry" if label == slot else label.lstrip("%")) == pred:
            return value
    return "poison"


def evaluate(ins, env, snapshot, pred, slot, calls):
    op = ins["op"]
    flags = ins.get("flags", {})
    if op == "icmp":
        operands = extract.icmp_operands(ins)
        width = int(extract.iw(ins["ty"]))
        if not operands:
            return None
        a, b = (read(env, v, width) for v in operands)
        if a is None or b is None:
            return None
        if extract.PTR_TYPE.fullmatch(ins["ty"]) and ins["pred"] in ("eq", "ne"):
            same = operands[0].startswith("%") and operands[0] == operands[1]
            apart = (a.hi is not None and b.hi is not None and (a.hi < b.lo or b.hi < a.lo))
            if same or apart:
                bit = int(same == (ins["pred"] == "eq"))
                return Span(bit, bit)
        return Span(0, 1)
    w = int(extract.iw(ins.get("ty"), 32)) or 32
    if op == "call" and "checked" not in ins:
        name = ins["callee"]
        if name in calls:
            return calls[name].clip(64)
        intrinsic = TOTAL_INTRINSIC.fullmatch(name or "")
        if intrinsic:
            width = int(intrinsic[2])
            if (intrinsic[1] != "bswap" or width % 16 == 0) and all(
                    read(env, arg, width) for arg in ins["args"]):
                return WORD
    if "pointer_bits" in ins:
        src, dst = (int(extract.iw(ins[k], ins["pointer_bits"])) for k in ("from", "to"))
        value = read(env, ins["v"], src)
        return value and value.clip(src).clip(dst)
    if op == "phi":
        return read(snapshot, incoming(ins, pred, slot), int(extract.iw(ins["ty"])))
    if op in SCALAR:
        a, b = read(env, ins["lhs"], w), read(env, ins["rhs"], w)
        if a is None or b is None:
            return None
        return binary(op, flags, w, a, b)
    if op == "freeze":
        return read(env, ins["v"], int(extract.iw(ins["ty"]))) or WORD
    if op == "alloca":
        return WORD
    if op == "gep" and (ins.get("byte_offset", 0) is not None or "stride_bytes" in ins):
        base = read(env, ins["base"], 64)
        if base and all(read(env, v, 64) for _, v in ins["steps"]):
            if base.hi is not None and base.lo >> 64 == base.hi >> 64:
                block = base.lo >> 64
                return Span(block << 64, ((block + 1) << 64) - 1)
            return WORD
    if op == "select":
        cond = read(env, ins["cond"], 1)
        if cond is None:
            return None
        width = int(extract.iw(ins["ty"]))
        if cond.hi == 0 or cond.lo > 0:
            return read(env, ins["f" if cond.hi == 0 else "t"], width)
        a, b = read(env, ins["t"], width), read(env, ins["f"], width)
        if a is None or b is None:
            return None
        return hull(a, b)
    if op in ("zext", "sext", "trunc"):
        fw, tw = int(extract.iw(ins["from"], 32)), int(extract.iw(ins["to"], 32))
        a = read(env, ins["v"], fw)
        if a is None or flags.get("nsw") or flags.get("nuw"):
            return None
        if op == "sext":
            if a.hi is not None and a.hi < 1 << max(0, min(fw, tw) - 1):
                return a
            return WORD
        s = a.clip(fw)
        if not flags.get("nneg") or s.hi < 1 << (fw - 1):
            return s.clip(tw)
    return None


def successors(term):
    names = [term[k] for k in ("target", "t", "f", "default") if k in term]
    return [l.lstrip("%") for l in names + [l for _, l in term.get("cases", [])]]


def store_value(ins):
    """Restrict payload search to scalar stores with a concrete SSA encoding."""
    match = re.fullmatch(r"store (?:volatile )?(i[1-9]\d*|ptr) ([-%@\w.$]+), ptr [-%@\w.$]+(?:,.*)?",
                         ins["raw"])
    if match and "Val.undef" not in extract.emit_insn(ins):
        return match[2], int(extract.iw(match[1]))
    return None


def transfer(body, pred, slot, snapshot, calls, *, check=False, returns=None, stores=None):
    env = snapshot.copy()
    for ins in body[:-1]:
        if stores is not None and ins["op"] == "store":
            operand = store_value(ins)
            stores.append(operand is not None and read(env, *operand) is not None)
        name = ins.get("result")
        if name:
            value = evaluate(ins, env, snapshot, pred, slot, calls)
            if value is None:
                env.pop(name, None)
            else:
                env[name] = value
    term = body[-1]
    selector = term.get("cond", term.get("v"))
    if check and term["op"] in ("cbr", "switch"):
        if not read(env, selector, 1 if term["op"] == "cbr" else 64):
            return None
    if returns is not None and term["op"] == "ret":
        width, values = returns
        values.append(read(env, term["v"], width) if term["v"] else Span(0, 0))
    edges = [(l, env) for l in successors(term)]
    if term["op"] == "cbr" and len(body) > 1:
        test = body[-2]
        if (test.get("pred") == "ult" and test["ty"].startswith("i") and
                test["result"] == selector and
                test["lhs"] != selector and test["lhs"] in env and
                test["rhs"].lstrip("-").isdigit()):
            w = int(extract.iw(test["ty"], 32)) or 32
            s = env[test["lhs"]]
            if s.hi is not None and s.hi < 1 << w:
                limit = max(0, int(test["rhs"]) % (1 << w) - 1)
                yes = env.copy()
                yes[test["lhs"]] = Span(s.lo, min(s.hi, limit))
                edges[0] = (edges[0][0], yes)
    if term["op"] == "cbr":
        value = read(env, selector, 1)
        if value is not None:
            if value.hi == 0:
                return edges[1:]
            if value.lo > 0:
                return edges[:1]
    return edges


def live_inputs(blocks):
    """Propagate uses to definitions. Phi alternatives read the old snapshot."""
    live = {label: set() for label in blocks}
    defs = {label: set() for label in blocks}
    preds = {label: set() for label in blocks}
    for label, body in blocks.items():
        for ins in body:
            uses = [ins.get(k) for k in ("lhs", "rhs", "v", "base", "cond")]
            if ins["op"] == "call" and TOTAL_INTRINSIC.fullmatch(ins["callee"] or ""):
                uses.extend(ins["args"])
            if ins["op"] == "store" and (operand := store_value(ins)):
                uses.append(operand[0])
            if ins["op"] == "select":
                uses.extend((ins["t"], ins["f"]))
            uses.extend(v for _, v in ins.get("steps", []))
            live[label].update(v for v in uses if v and v.startswith("%") and v not in defs[label])
            live[label].update(v for v, _ in ins.get("incoming", []) if v.startswith("%"))
            defs[label].add(ins.get("result"))
        for dst in successors(body[-1]):
            preds[dst].add(label)
    pending = set(blocks)
    while pending:
        dst = pending.pop()
        for src in preds[dst]:
            extra = live[dst] - defs[src] - live[src]
            if extra:
                live[src].update(extra)
                pending.add(src)
    return live


def hull(a, b):
    if a.hi is None or b.hi is None:
        return WORD
    return Span(min(a.lo, b.lo), max(a.hi, b.hi))


def join(a, b, thresholds=()):
    merged = {}
    for n in a.keys() & b.keys():
        s, t = a[n], b[n]
        span = hull(s, t)
        if span.hi is None or not thresholds:
            merged[n] = span
            continue
        lo, hi = span.lo, span.hi
        if lo < s.lo:
            lo = max(k for k in thresholds if k <= lo)
        if hi > s.hi:
            hi = next((k for k in thresholds if k >= hi), None)
        merged[n] = WORD if hi is None else Span(lo, hi)
    return merged


def infer(fn, calls=None, results=None, *, selectors=True, parameters=True):
    calls = calls or {}
    blocks = dict(fn["blocks"])
    if "entry" not in blocks or len(blocks) != len(fn["blocks"]):
        return None
    thresholds = {0, 1}
    for body in blocks.values():
        if not body or body[-1]["op"] not in ("ret", "br", "cbr", "switch", "unreachable"):
            return None
        if any(dst not in blocks for dst in successors(body[-1])):
            return None
        past_phi = False
        for ins in body[:-1]:
            if ins["op"] not in SUPPORTED or (past_phi and ins["op"] == "phi"):
                return None
            past_phi |= ins["op"] != "phi"
            width = int(extract.iw(ins.get("ty"), 32)) or 32
            thresholds.update(((1 << width) - 1, (1 << (width - 1)) - 1))
            values = [ins.get("lhs", ""), ins.get("rhs", "")]
            values.extend(v for v, _ in ins.get("incoming", []))
            for value in values:
                if value.isdigit():
                    k = int(value)
                    thresholds.update((max(0, k-1), k, k+1))
    thresholds = sorted(thresholds)
    live = live_inputs(blocks)
    index = {l: i for i, l in enumerate(blocks)}
    start = ("", "entry")
    initial = {n: WORD for n in fn["pnames"] if n in live["entry"]} if parameters else {}
    cuts = {start: initial}
    pending = deque([start])
    queued = {start}

    def visit(key):
        pred, label = key
        edges = transfer(blocks[label], pred, fn.get("entry_slot"), cuts[key], calls)
        return [((label, dst), {k: env[k] for k in live[dst] if k in env})
                for dst, env in edges]

    while pending:
        key = pending.popleft()
        queued.remove(key)
        for dest, candidate in visit(key):
            # Every cycle has at least one non-increasing edge, including
            # irreducible loops and self edges.
            src, dst = dest
            if dest in cuts:
                candidate = join(cuts[dest], candidate,
                                 thresholds if index[dst] <= index[src] else ())
            if cuts.get(dest) != candidate:
                cuts[dest] = candidate
                if dest not in queued:
                    pending.append(dest)
                    queued.add(dest)

    # Recompute the image without widening. Only demand defined selectors
    # after narrowing, since an overshoot may temporarily lose a bound.
    for iteration in range(len(blocks) + 1):
        image = {start: initial}
        for key in cuts:
            for dest, env in visit(key):
                image[dest] = join(image[dest], env) if dest in image else env
        if any(k not in cuts or join(cuts[k], v) != cuts[k] for k, v in image.items()):
            return None
        if image == cuts or iteration == len(blocks):
            break
        cuts = image
    returns = (int(extract.iw(fn["ret"])), results) if results is not None else None
    for (pred, label), env in cuts.items():
        if transfer(blocks[label], pred, fn.get("entry_slot"), env, calls,
                    check=selectors, returns=returns) is None:
            return None
    return cuts


def bound(s):
    return "none" if s.hi is None else f"some ⟨{s.lo}, {s.hi}⟩"


def certificate(cuts):
    def binding(name, s):
        return f"({json.dumps(name[1:])}, {bound(s)})"

    rows = []
    for (p, l), env in sorted(cuts.items()):
        values = ", ".join(binding(n, s) for n, s in sorted(env.items()))
        rows.append(f"⟨{json.dumps(p)}, {json.dumps(l)}, [{values}]⟩")
    return "[" + ", ".join(rows) + "]"


HEADER = """import Solver.Llvm.ReducedProduct
open Klean.Llvm Solver.EndToEnd
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""


def declaration(fn):
    out = StringIO()
    extract.emit_lean_fn(out, fn)
    code, sep, _ = out.getvalue().partition("\ndef asmSites_")
    if not sep:
        raise ValueError("missing emitted function boundary")
    return code + "\n"


@dataclass(frozen=True)
class Proposal:
    cuts: dict
    post: Span | None
    dependencies: tuple


def propose(fn, bindings, posts, *, selectors=True):
    """A result bound must cover every reachable return, including phi alternatives."""
    deps = {name: i for name, i in bindings.items() if posts.get(i) is not None}
    if deps:
        used = {ins["callee"] for _, _, ins in extract.instructions(fn)
                if ins["op"] == "call" and ins.get("result")}
        deps = {name: i for name, i in deps.items() if name in used}
    results = []
    cuts = infer(fn, {name: posts[i] for name, i in deps.items()}, results, selectors=selectors)
    if cuts is None:
        return None
    post = None
    if results and None not in results:
        post = (WORD if any(s.hi is None for s in results) else
                Span(min(s.lo for s in results), max(s.hi for s in results)))
    return Proposal(cuts, post, tuple(sorted(deps.values())))


def inventory(files):
    units, functions, rows = {}, [], []
    for path in files:
        data = Path(path).read_bytes()
        units[str(path)] = sha256(data).hexdigest()
        text = data.decode()
        parsed = list(extract.iter_functions(text))
        rows.extend(scc_summary.scan_functions(str(path), text, parsed, set(), {}))
        for fn in parsed:
            fn["file"] = str(path)
            del fn["body"], fn["header"]
        functions.extend(parsed)
    scc_summary.resolve(rows, {}, set())
    bindings, graph = [], {}
    for i, row in enumerate(rows):
        names = {}
        for site in row["sites"]:
            if site["indirect"]:
                continue
            name = site["operand"][1:]
            targets = site["targets"]
            dst = targets[0] if len(targets) == 1 else None
            # A name in an effect request carries no site index. Every
            # occurrence must agree on the definition and scalar ABI.
            names[name] = dst if names.get(name, dst) == dst else None
        bindings.append(names)
        graph[i] = sorted({j for j in names.values() if j is not None})
    return units, functions, bindings, graph


def analyze(functions, bindings, graph):
    """Callee-first proposals. Start each recursive group at defined words.
    Drop any member whose returns cannot establish its own hypothesis and
    re-evaluate the other members without that result. Lean checks the final
    simultaneous post-fixpoint on the supplied bodies."""
    posts, plans, ranks = {}, {}, {}
    for rank, group in enumerate(scc_summary.tarjan(graph)):
        local = {}
        for i in group:
            ranks[i] = rank
            local[i] = propose(functions[i], {}, {}, selectors=False)
            posts[i] = WORD
        while True:
            removed = False
            for i in group:
                if posts[i] is None:
                    continue
                plan = local[i]
                if plan and graph[i] and plan.post in (None, WORD):
                    # A freeze can already return a defined word locally.
                    # Retain call dependencies only if they improve that fact.
                    refined = propose(functions[i], bindings[i], posts, selectors=False)
                    if plan.post is None or (refined and refined.post not in (None, WORD)):
                        plan = refined
                if not plan or plan.post is None:
                    posts[i] = None
                    removed = True
                plans[i] = plan
            if not removed:
                break
        for i in group:
            if posts[i] is not None:
                posts[i] = plans[i].post
    return posts, plans, ranks


def dispatch(i, functions, bindings, posts, plans):
    """Prefer a proof robust to every external reply. Otherwise include
    just the transitive definitions used for this invocation."""
    fn = functions[i]
    root = propose(fn, {}, {})
    if root:
        # No result summary is needed for the root. A shared parameter
        # invariant handles switches with many destinations in linear space.
        return compact(functions, {i: replace(root, post=None)})
    if not any(posts.get(j) is not None for j in bindings[i].values()):
        return None
    root = propose(fn, bindings[i], posts)
    if not root:
        return None
    # Recursive users of the root need the same return guarantee that
    # was used during the simultaneous check.
    selected = closure(i, replace(root, post=posts[i]), functions, bindings, plans)
    return compact(functions, selected) if selected else None


def closure(root, proposal, functions, bindings, plans):
    """The emitted effect interface has a flat namespace. Never conflate
    two translation-unit-local definitions in a transitive proof."""
    names, todo, selected = {}, [root], {}
    while todo:
        i = todo.pop()
        name = functions[i]["name"]
        if name in names:
            if names[name] != i:
                return None
            continue
        names[name] = i
        selected[i] = proposal if i == root else plans[i]
        todo.extend(selected[i].dependencies)
    for i in names.values():
        for name, j in bindings[i].items():
            if name in names and names[name] != j:
                return None
    return selected


def uniform(fn, plan, calls, selectors):
    """Try the same parameter invariant at every block, including dead ones.
    A missing phi snapshot yields no facts. A shared proof must establish
    the same result bound as the sparse proposal."""
    params = dict.fromkeys(fn["pnames"], WORD)
    values = []
    returns = int(extract.iw(fn["ret"])), values
    for _, body in fn["blocks"]:
        edges = transfer(body, None, fn.get("entry_slot"), params, calls,
                         check=selectors, returns=returns)
        if edges is None or any(not params.keys() <= env.keys() for _, env in edges):
            return False
    post = plan.post
    if post is None:
        return True
    return all(s and (post.hi is None or
                      (s.hi is not None and post.lo <= s.lo and s.hi <= post.hi))
               for s in values)


def compact(functions, proposals):
    result = {}
    for pos, (i, plan) in enumerate(proposals.items()):
        calls = {functions[j]["name"]: proposals[j].post for j in plan.dependencies}
        shared = uniform(functions[i], plan, calls, pos == 0)
        result[i] = replace(plan, cuts={}) if shared else plan
    return result


def table(index, functions, proposals, ranks, *, selectors=True):
    chunks, rows = [], []
    for pos, (i, plan) in enumerate(proposals.items()):
        fn = functions[i]
        ns = f"Cut{index}_{pos}"
        name = f"{ns}.fn_{extract.lean_symbol(fn['name'])}"
        post = f"some ({bound(plan.post)})" if plan.post else "none"
        chunks.append(f"namespace {ns}\n{declaration(fn)}end {ns}\n"
                      f"def {ns}.row : Reduced.Row := "
                      f"⟨{name}, {certificate(plan.cuts)}, {ranks[i]}, {post}, {str(selectors and pos == 0).lower()}⟩\n")
        rows.append(f"{ns}.row")
    return "".join(chunks), rows


def theorem(index, functions, proposals, ranks):
    declarations, rows = table(index, functions, proposals, ranks)
    return (declarations +
            f"theorem cert_{index} : Reduced.Certified {rows[0]}.fn [{', '.join(rows)}] :=\n"
            f"  Reduced.compose (by decide +kernel)\n")


@dataclass(frozen=True)
class Effects:
    defined: bool
    readonly: bool
    marked: tuple | None

    def policy(self):
        order = "none" if self.marked is None else f"some {json.dumps(self.marked)}"
        return f"⟨{str(self.defined).lower()}, {str(self.readonly).lower()}, {order}⟩"

    def properties(self):
        return [key for key, ok in zip(MEMORY, (self.defined, self.readonly, self.marked is not None))
                if ok]


MEMORY = ("DefinedStores", "ReadOnly", "AccessOrder")


def effects(fn, cuts, calls):
    """Check every incoming snapshot separately. Propagate the write phase
    over the union of live edges, including back edges."""
    blocks = dict(fn["blocks"])
    edges = {label: set() for label in blocks}
    loads, writes, payloads = set(), set(), []
    ordered = True
    for (pred, label), env in cuts.items():
        if pred:
            edges[pred].add(label)
        body = blocks[label]
        transfer(body, pred, fn.get("entry_slot"), env, calls, stores=payloads)
        written = False
        for ins in body[:-1]:
            if ins["op"] == "store":
                written = True
                writes.add(label)
            if ins["op"] == "load":
                ordered &= not written
                loads.add(label)
    marked, todo = set(), list(writes)
    while todo:
        for dst in edges[todo.pop()] - marked:
            marked.add(dst)
            todo.append(dst)
    # Compare the same syntactic load/store population even when a
    # selector proves one of the two operations unreachable.
    mixed = {"load", "store"} <= {ins["op"] for _, _, ins in extract.instructions(fn)}
    order = tuple(sorted(marked)) if mixed and ordered and not loads & marked else None
    return Effects(bool(payloads) and all(payloads), not writes, order)


def memory_plan(i, functions, bindings, posts, plans):
    fn = functions[i]
    instructions = [ins for _, _, ins in extract.instructions(fn)]
    # Keep unsupported effects and unmapped instructions out of this inventory.
    if any(ins["op"] == "call_asm" or ins.get("indirect") for ins in instructions):
        return None
    if "Instr.extram" in declaration(fn):
        return None
    has_store = any(ins["op"] == "store" for ins in instructions)
    if not has_store:
        from forward import intrinsic
        if any(ins["op"] == "call" and "checked" not in ins and not intrinsic(ins)
               for ins in instructions):
            return None
    local = propose(fn, {}, {}, selectors=False)
    if local is None:
        return None
    selected = {i: local}
    policy = effects(fn, local.cuts, {})
    # Keep a proof independent of external results whenever it suffices.
    needs_order = policy.marked is None and any(ins["op"] == "load" for ins in instructions)
    if not policy.readonly and (not policy.defined or needs_order) and any(
            posts.get(j) is not None for j in bindings[i].values()):
        root = propose(fn, bindings[i], posts, selectors=False)
        if root and (group := closure(i, replace(root, post=posts[i]), functions, bindings, plans)):
            calls = {functions[j]["name"]: posts[j] for j in root.dependencies}
            improved = effects(fn, root.cuts, calls)
            if improved.readonly or set(improved.properties()) > set(policy.properties()):
                policy, selected = improved, group
    if not policy.properties():
        return None
    return selected, policy


def memory_theorem(index, functions, proposals, ranks, policy):
    declarations, rows = table(index, functions, proposals, ranks, selectors=False)
    return (declarations +
            f"theorem cert_{index} : Reduced.EffectsCertified {rows[0]} [{', '.join(rows[1:])}] "
            f"{policy.policy()} :=\n  Reduced.certifyEffects (by decide +kernel)\n")


def solve(files, shard_size, report_path, output, *, memory=False):
    pending, rows = [], []

    def flush():
        if not pending:
            return
        code = HEADER + "".join(pending)
        cache.run_lean(code, len(pending), cache.MEMORY_MIB)
        if output:
            directory = Path(output)
            directory.mkdir(parents=True, exist_ok=True)
            (directory / f"Cutpoints{len(rows)}.lean").write_text(
                cache.AUDIT_IMPORT + code + cache.AUDIT.format(len(pending)))
        pending.clear()

    units, functions, bindings, graph = inventory(files)
    posts, plans, ranks = analyze(functions, bindings, graph)
    for i, fn in enumerate(functions):
        row = dict(file=fn["file"], name=fn["name"], status="no selector")
        rows.append(row)
        if memory:
            row.update(status="inconclusive", properties=[])
            result = memory_plan(i, functions, bindings, posts, plans)
            if not result:
                continue
            selected, policy = result
            code = memory_theorem(len(pending), functions, selected, ranks, policy)
            post = selected[i].post
            row.update(properties=policy.properties(), marked=policy.marked,
                       return_bound=dict(lo=post.lo, hi=post.hi) if post else None)
        else:
            if not any(ins["op"] in ("cbr", "switch") for _, _, ins in extract.instructions(fn)):
                continue
            selected = dispatch(i, functions, bindings, posts, plans)
            if not selected:
                row.update(status="inconclusive")
                continue
            code = theorem(len(pending), functions, selected, ranks)
        pending.append(code)
        row.update(status="closed", ssa_sha256=sha256(declaration(fn).encode()).hexdigest(),
                   certificate_sha256=sha256(code.encode()).hexdigest(), cuts=len(selected[i].cuts),
                   uses_summary=bool(selected[i].dependencies), dependencies=list(selected)[1:],
                   arbitrary_results="Instr.extram" in code or "Callee.asm" in code or
                                     "Callee.indirect" in code)
        if len(pending) == shard_size:
            flush()
    flush()

    def counts(count):
        return dict(Extracted=len(rows), LocallyCertified=count,
                    ConditionallyMachineVerified=count, ClosedForProperty=count)

    if memory:
        tiers = {key: counts(sum(key in r["properties"] for r in rows)) for key in MEMORY}
        title, proof = "memory effects of the issuing SSA invocation", "certifyEffects"
    else:
        tiers = counts(sum(r["status"] == "closed" for r in rows))
        title, proof = "defined branch and switch selectors", "compose"
    report = dict(property=title, unit="emitted SSA function",
                  theorem="Klean.Llvm.Reduced." + proof, tiers=tiers, ir_sha256=units, functions=rows)
    if report_path:
        Path(report_path).write_text(json.dumps(report, indent=1))
    print(json.dumps(tiers))
    return 0
