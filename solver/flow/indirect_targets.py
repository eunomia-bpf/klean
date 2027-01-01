"""Field-sensitive proposals for the call graph checker.

A typed LLVM 'ptr @f' initializer is a symbolic relocation. The binding of
the selected definition to loaded bytes is a separate Lean obligation.
Untracked values mean top, never the empty set. Mutable globals require an
explicit ownership projection, including entry contents and interference.
"""
from collections import deque
from dataclasses import dataclass
import re

from summary import extract, flow


@dataclass(frozen=True)
class Targets:
    initial: frozenset
    updates: frozenset = frozenset()
    needs_ownership: bool = False

    def union(self, other):
        if other is None:
            return None
        return Targets(self.initial | other.initial, self.updates | other.updates,
                       self.needs_ownership or other.needs_ownership)


def join(values):
    result = Targets(frozenset())
    for value in values:
        if value is None:
            return None
        result = result.union(value)
    return result if result.initial else None


def initializers(text, owned):
    """Index nested aggregates by typed field path, retaining unknown leaves."""
    roots, slots, mutable = {}, {}, set()

    def visit(item, key, protected):
        ty, pos = extract.read_ty(item, 0)
        value = item[pos:].strip()
        if value.startswith("<{") and value.endswith("}>"):
            value = value[1:-1]
        if value.startswith(("[", "{")) and value.endswith(("]", "}")):
            for i, part in enumerate(extract.split_top(value[1:-1])):
                visit(part.strip(), (*key, i), protected)
        elif ty == "ptr" and re.fullmatch(rf"@{extract.SYMBOL}", value):
            slots[key] = Targets(frozenset([value[1:]]), needs_ownership=protected)
            if protected:
                mutable.add(key)

    for line in text.splitlines():
        if not line.startswith("@") or "ptr @" not in line:
            continue
        m = re.match(rf"(@{extract.SYMBOL}) = [\w ]*?\b(constant|global) (.*)", line)
        if not m or (m[2] == "global" and m[1][1:] not in owned):
            continue
        item = extract.split_top(m[3])[0].strip()
        roots[m[1]] = extract.read_ty(item, 0)[0]
        visit(item, (m[1],), m[2] == "global")
    return roots, slots, mutable


def addresses(ins, roots, slots):
    """Accept in-object typed GEP paths. A dynamic final array index
    selects all elements only if every element is subsequently resolved."""
    base, ty = ins["base"], ins["elem"]
    steps = [v for _, v in ins["steps"]]
    if roots.get(base) != ty or not steps or steps[0] != "0":
        return None
    if len(steps) == 2 and steps[1].startswith("%"):
        array = re.fullmatch(r"\[(\d+) x ptr\]", ty)
        if array and int(array[1]) <= len(slots):
            return [(base, i) for i in range(int(array[1]))]
    if all(i.isdigit() for i in steps[1:]):
        return [(base, *(int(i) for i in steps[1:]))]
    return None


def points_to(fn, tables):
    """Forward worklist with simultaneous phi on incoming edges.

    A store to an owned slot extends the permitted replacements. Calls,
    unclassified writes and alias uncertainty kill mutable memory facts,
    but cannot retroactively change a previously loaded SSA register.
    """
    roots, slots, mutable = tables
    blocks = fn["blocks"]
    if not blocks or not any(i.get("indirect") for _, b in blocks for i in b):
        return {}
    labels = {name: n for n, (name, _) in enumerate(blocks)}
    if len(labels) != len(blocks):
        return {}
    successors = [[] for _ in blocks]
    for src, dst in flow.cfg_of_fn(fn)["edges"]:
        successors[src].append(dst)
    pointers = {}
    for _, block in blocks:
        if not block or block[-1]["op"] not in ("ret", "br", "cbr", "switch", "unreachable"):
            return {}
        for ins in block:
            if ins["op"] == "gep":
                pointers[ins["result"]] = addresses(ins, roots, slots)

    def locate(addr):
        if addr in roots:
            return [(addr,)]
        if addr.startswith("getelementptr"):
            m = re.fullmatch(r"getelementptr( inbounds)? \((.*)\)", addr)
            if m:
                gep = extract.parse_one_insn("getelementptr " + m[2])
                return addresses(gep, roots, slots)
        return pointers.get(addr)

    def value(env, operand):
        if re.fullmatch(rf"@{extract.SYMBOL}", operand):
            return Targets(frozenset([operand[1:]]))
        return env.get(operand)

    incoming = {0: {k: slots[k] for k in mutable}}
    pending = deque([0])
    result = {}
    while pending:
        b = pending.popleft()
        label, block = blocks[b]
        state = incoming[b].copy()
        for index, ins in enumerate(block):
            op, dest = ins["op"], ins.get("result")
            if op == "phi":
                continue
            if ins.get("indirect"):
                result[b, index] = value(state, ins["operand"])
            fact = None
            if op == "select" and ins["ty"] == "ptr":
                fact = join(value(state, ins[k]) for k in ("t", "f"))
            elif op == "load":
                parts = extract.split_top(ins["raw"])
                if len(parts) > 1 and parts[0] == "load ptr" and parts[1].strip().startswith("ptr "):
                    keys = locate(parts[1].strip()[4:])
                    fact = join(state.get(k) if k in mutable else slots.get(k) for k in keys or [])
            elif mutable and op in ("store", "call", "call_asm", "extram", "atomicrmw", "cmpxchg"):
                parts = extract.split_top(ins["raw"]) if op == "store" else []
                if (len(parts) > 1 and parts[0].startswith("store ptr ")
                        and parts[1].strip().startswith("ptr ")):
                    keys = locate(parts[1].strip()[4:])
                    new = value(state, parts[0][10:])
                    if keys and new and all(k in mutable for k in keys):
                        for k in keys:
                            if k in state:
                                old = state[k]
                                state[k] = Targets(old.initial, old.updates | new.initial | new.updates, True)
                        continue
                for k in mutable:
                    state.pop(k, None)
            if dest:
                if fact:
                    state[dest] = fact
                else:
                    state.pop(dest, None)
        for dst in successors[b]:
            edge = state.copy()
            for phi in blocks[dst][1]:
                if phi["op"] != "phi":
                    break
                pred = fn["entry_slot"] if b == 0 and fn["entry_slot"] else "%" + label
                operands = [v for v, src in phi["incoming"] if src == pred]
                fact = value(state, operands[0]) if len(operands) == 1 else None
                if fact:
                    edge[phi["result"]] = fact
                else:
                    edge.pop(phi["result"], None)
            if dst in incoming:
                old = incoming[dst]
                edge = {k: old[k].union(edge[k]) for k in old.keys() & edge.keys()}
                if edge == old:
                    continue
            incoming[dst] = edge
            pending.append(dst)
    return result
