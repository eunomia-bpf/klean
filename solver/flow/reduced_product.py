"""Untrusted invariant search for defined branch and switch selectors.

Each cutpoint is an incoming CFG edge. Absence from the edge map means
unreachable, absence from the register map means possibly poison. The
checker independently evaluates every instruction, guard, and successor.
"""
from collections import deque
from dataclasses import dataclass
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path

import cache
from summary import extract


@dataclass(frozen=True)
class Span:
    lo: int = 0
    hi: int | None = None

    def clip(self, width):
        return self if self.hi is not None and self.hi < 1 << width else Span(0, (1 << width) - 1)

    def signed(self, width):
        sign = 1 << (width - 1)
        if self.hi < sign:
            return self
        if self.lo >= sign:
            return Span(self.lo - 2 * sign, self.hi - 2 * sign)
        return Span(-2 * sign, 2 * sign)


WORD = Span()
SCALAR = {"add", "sub", "mul", "and", "or", "xor", "shl", "ashr", "lshr",
          "udiv", "sdiv", "urem", "srem"}
SUPPORTED = SCALAR | {"phi", "icmp", "zext", "sext", "trunc", "freeze",
                      "select", "gep", "alloca", "load", "store"}


def read(env, value, width):
    if value.startswith("%"):
        return env.get(value)
    if value.startswith("@") or value in ("false", "null", "zeroinitializer"):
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
    if op == "add" and a.hi + b.hi < 1 << width:
        x, y = a.signed(width), b.signed(width)
        sign = 1 << (width - 1)
        if not flags.get("nsw") or (-sign <= x.lo + y.lo and x.hi + y.hi < sign):
            return Span(a.lo + b.lo, a.hi + b.hi)
    wrap = flags.get("nsw") or flags.get("nuw")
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


def evaluate(ins, env, snapshot, pred, slot):
    op = ins["op"]
    flags = ins.get("flags", {})
    w = int(extract.iw(ins.get("ty"), 32)) or 32
    if op == "phi":
        return read(snapshot, incoming(ins, pred, slot), int(extract.iw(ins["ty"])))
    if op in SCALAR or op == "icmp":
        a, b = read(env, ins["lhs"], w), read(env, ins["rhs"], w)
        if a is None or b is None:
            return None
        return Span(0, 1) if op == "icmp" else binary(op, flags, w, a, b)
    if op in ("alloca", "freeze"):
        return WORD
    if op == "gep":
        base = read(env, ins["base"], 64)
        if base and all(read(env, v, 64) for _, v in ins["steps"]):
            if base.hi is not None and base.lo >> 64 == base.hi >> 64:
                block = base.lo >> 64
                return Span(block << 64, ((block + 1) << 64) - 1)
            return WORD
    if op == "select" and all(read(env, ins[k], w) for k in ("cond", "t", "f")):
        return WORD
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


def transfer(body, pred, slot, snapshot, *, check=False):
    env = snapshot.copy()
    for ins in body[:-1]:
        name = ins.get("result")
        if name:
            value = evaluate(ins, env, snapshot, pred, slot)
            if value is None:
                env.pop(name, None)
            else:
                env[name] = value
    term = body[-1]
    selector = term.get("cond", term.get("v"))
    if check and term["op"] in ("cbr", "switch"):
        if not read(env, selector, 1 if term["op"] == "cbr" else 64):
            return None
    edges = [(l, env) for l in successors(term)]
    if term["op"] == "cbr" and len(body) > 1:
        test = body[-2]
        if (test.get("pred") == "ult" and test["result"] == selector and
                test["lhs"] != selector and test["lhs"] in env and
                test["rhs"].lstrip("-").isdigit()):
            w = int(extract.iw(test["ty"], 32)) or 32
            s = env[test["lhs"]]
            if s.hi is not None and s.hi < 1 << w:
                limit = max(0, int(test["rhs"]) % (1 << w) - 1)
                yes = env.copy()
                yes[test["lhs"]] = Span(s.lo, min(s.hi, limit))
                edges[0] = (edges[0][0], yes)
    return edges


def live_inputs(blocks):
    """Propagate uses to definitions. Phi alternatives read the old snapshot."""
    live = {label: set() for label in blocks}
    defs = {label: set() for label in blocks}
    preds = {label: set() for label in blocks}
    for label, body in blocks.items():
        for ins in body:
            uses = [ins.get(k) for k in ("lhs", "rhs", "v", "base", "cond")]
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


def join(a, b, thresholds=()):
    merged = {}
    for n in a.keys() & b.keys():
        s, t = a[n], b[n]
        if s.hi is None or t.hi is None:
            merged[n] = WORD
            continue
        lo, hi = min(s.lo, t.lo), max(s.hi, t.hi)
        if thresholds and lo < s.lo:
            lo = max(k for k in thresholds if k <= lo)
        if thresholds and hi > s.hi:
            hi = next((k for k in thresholds if k >= hi), None)
        merged[n] = WORD if hi is None else Span(lo, hi)
    return merged


def infer(fn):
    blocks = dict(fn["blocks"])
    if "entry" not in blocks or len(blocks) != len(fn["blocks"]):
        return None
    thresholds = {0, 1}
    for body in blocks.values():
        if not body or body[-1]["op"] not in ("ret", "br", "cbr", "switch"):
            return None
        if any(dst not in blocks for dst in successors(body[-1])):
            return None
        past_phi = False
        for ins in body[:-1]:
            if (ins["op"] not in SUPPORTED or ins.get("byte_offset", 0) is None or
                    (past_phi and ins["op"] == "phi")):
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
    initial = {n: WORD for n in fn["pnames"] if n in live["entry"]}
    cuts = {start: initial}
    pending = deque([start])
    queued = {start}

    def visit(key):
        pred, label = key
        edges = transfer(blocks[label], pred, fn.get("entry_slot"), cuts[key])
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
        if any(join(cuts[k], v) != cuts[k] for k, v in image.items()):
            return None
        if image == cuts or iteration == len(blocks):
            break
        cuts = image
    for (pred, label), env in cuts.items():
        if transfer(blocks[label], pred, fn.get("entry_slot"), env, check=True) is None:
            return None
    return cuts


def certificate(cuts):
    def binding(name, s):
        bound = "none" if s.hi is None else f"some ⟨{s.lo}, {s.hi}⟩"
        return f"({json.dumps(name[1:])}, {bound})"

    rows = []
    for (p, l), env in sorted(cuts.items()):
        values = ", ".join(binding(n, s) for n, s in sorted(env.items()))
        rows.append(f"⟨{json.dumps(p)}, {json.dumps(l)}, [{values}]⟩")
    return "[" + ", ".join(rows) + "]"


HEADER = """import Solver.Llvm.ReducedProduct
open Klean.Llvm Solver.EndToEnd
set_option maxRecDepth 100000
"""


def declaration(fn):
    out = StringIO()
    extract.emit_lean_fn(out, fn)
    code, sep, _ = out.getvalue().partition("\ndef asmSites_")
    if not sep:
        raise ValueError("missing emitted function boundary")
    return code + "\n"


def theorem(index, fn, code, proof):
    name = f"Cut{index}.fn_{extract.lean_symbol(fn['name'])}"
    return (f"namespace Cut{index}\n{code}end Cut{index}\n"
            f"theorem cert_{index} : Dispatch.Verified {name} false :=\n"
            f"  Reduced.verified (cs := {proof}) (by decide +kernel)\n")


def solve(files, shard_size, report_path, output):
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

    units = {}
    for path in files:
        data = Path(path).read_bytes()
        units[str(path)] = sha256(data).hexdigest()
        for fn in extract.iter_functions(data.decode()):
            row = dict(file=str(path), name=fn["name"], status="no selector")
            rows.append(row)
            if not any(i["op"] in ("cbr", "switch") for _, _, i in extract.instructions(fn)):
                continue
            cuts = infer(fn)
            if cuts is None:
                row.update(status="inconclusive")
                continue
            code, proof = declaration(fn), certificate(cuts)
            pending.append(theorem(len(pending), fn, code, proof))
            row.update(status="closed", ssa_sha256=sha256(code.encode()).hexdigest(),
                       certificate_sha256=sha256(proof.encode()).hexdigest(), cuts=len(cuts))
            if len(pending) == shard_size:
                flush()
    flush()
    count = sum(r["status"] == "closed" for r in rows)
    tiers = dict(Extracted=len(rows), LocallyCertified=count,
                 ConditionallyMachineVerified=count, ClosedForProperty=count)
    report = dict(property="defined branch and switch selectors", unit="emitted SSA function",
                  theorem="Klean.Llvm.Reduced.verified", tiers=tiers, ir_sha256=units, functions=rows)
    if report_path:
        Path(report_path).write_text(json.dumps(report, indent=1))
    print(json.dumps(tiers))
    return 0
