"""Price individual incoming edges, including successful conversion facts."""
from collections import deque
import json
import re

import forward
import reduced_product as rp


def dag(blocks, edges):
    """A stopped input to a join need not stop every other input."""
    graph = {e: set(targets) for e, targets in edges.items()}
    if forward.cycles(graph):
        return
    index = {e: i for i, e in enumerate(edges)}
    credit = {}

    def cost(edge):
        if edge not in credit:
            credit[edge] = forward.block_cost(blocks[edge[1]]) + max(map(cost, edges[edge]), default=0)
        return credit[edge]

    rows = []
    for edge, targets in edges.items():
        pred, label = edge
        links = [index[t] for t in targets]
        yes, no = (links + [0, 0])[:2]
        if blocks[label][-1]["op"] == "switch":
            yes = no = 0
            for link in reversed(links):
                yes = yes * len(index) + link
        rows.append(f'⟨{json.dumps(pred)}, {json.dumps(label)}, {cost(edge)}, '
                    f'0, "", 0, 0, 0, {yes}, {no}, []⟩')
    return dict(limit=credit["", "entry"], rows="#[" + ", ".join(rows) + "]",
                points=len(rows), induction=0, ranking="acyclic-pricing")


def selective(fn):
    """Preserve ranked components when a different component needs an invariant."""
    blocks = dict(fn["blocks"])
    graph = {l: forward.edges(b[-1]) for l, b in blocks.items()}
    if any(not dsts <= blocks.keys() for dsts in graph.values()):
        return
    needed = set()
    for component in forward.cycles(graph):
        if not forward.regions(component, blocks, graph, fn.get("entry_slot")):
            needed.update(component)
    if needed:
        return offset(fn, needed)


def single(fn):
    """Try one blocked label, retaining ranks in the rest of its component."""
    blocks = dict(fn["blocks"])
    graph = {l: forward.edges(b[-1]) for l, b in blocks.items()}
    if any(not dsts <= blocks.keys() for dsts in graph.values()):
        return
    if not any(len(c) > 1 for c in forward.cycles(graph)):
        return
    for label, body in blocks.items():
        if not any(fixed_offset(i) for i in body):
            continue
        residual = {**graph, label: set()}
        if not any(len(group) > 1 for c in forward.cycles(residual)
                   if (group := forward.regions(c, blocks, residual, fn.get("entry_slot")))):
            continue
        plan = offset(fn, {label})
        if plan and plan["ranking"] == "lexicographic":
            return plan


def fixed_offset(ins):
    return (ins["op"] == "gep" and ins["elem"] in ("i8", "i16", "i32", "i64", "ptr")
            and len(ins["steps"]) == 1 and ins["steps"][0][1].lstrip("-").isdigit()
            and int(ins["steps"][0][1]) != 0)


def offset(fn, labels=None):
    blocks = dict(fn["blocks"])
    if "entry" not in blocks or any(b[-1]["op"] not in forward.TERMS or
                                    not forward.edges(b[-1]) <= blocks.keys() for b in blocks.values()):
        return
    # Some constant store operands lower to two undefined values. Their
    # original textual address cannot force a concrete register in this SSA.
    uses = {label: [i if i["op"] != "store" or "Val.undef Val.undef" not in rp.extract.emit_insn(i)
                    else {"op": "store", "raw": ""} for i in b] for label, b in blocks.items()}
    incoming = {("", "entry"): set()}
    todo = deque(incoming)
    links, stopped = {}, {}
    while todo:
        edge = pred, label = todo.popleft()
        body = blocks[label]
        words = incoming[edge].copy()
        casts = {i["v"] for i in body if i["op"] == "ptrtoint" and i.get("pointer_bits")}
        stopped.pop(edge, None)
        links[edge] = []
        for j, ins in enumerate(body[:-1]):
            op = ins["op"]
            # A loop iteration can redefine a fact carried on the back edge.
            # Phi sources are still read from the predecessor snapshot.
            words.discard(ins.get("result"))
            if op == "phi" and rp.incoming(ins, pred, fn.get("entry_slot")) in incoming[edge]:
                words.add(ins["result"])
            elif op == "load" and re.match(r"load (?:atomic )?(?:volatile )?ptr,", ins["raw"]):
                words.add(ins["result"])
            elif op == "ptrtoint" and ins.get("pointer_bits"):
                words.add(ins["v"])
            elif (fixed_offset(ins) and (labels is None or label in labels)
                  and ins["base"] in words | casts
                  and ins["base"] in forward.demanded_words(uses[label][j:])):
                stopped[edge] = j
                break
        else:
            for dst in rp.successors(body[-1]):
                target = label, dst
                links[edge].append(target)
                if target not in incoming or not incoming[target] <= words:
                    incoming[target] = words & incoming.get(target, words)
                    todo.append(target)
    if not stopped:
        return
    plan = dag(blocks, links)
    if not plan:
        live = {label for _, label in links}
        exits = {e[1] for e, targets in links.items() if targets}
        pricing = {l: b if l in exits else b[:-1] + [{"op": "unreachable"}] *
                   (1 + forward.block_cost(b) - len(b)) for l, b in blocks.items() if l in live}
        graph = {l: forward.edges(b[-1]) for l, b in pricing.items()}
        plan = forward.linear_bound(fn, pricing, graph)
        if not plan:
            return

    wanted = {blocks[l][j]["base"] for (_, l), j in stopped.items()}
    changed = True
    while changed:
        size = len(wanted)
        for b in blocks.values():
            for ins in b:
                if ins["op"] == "phi" and ins["result"] in wanted:
                    wanted.update(v for v, _ in ins["incoming"])
        changed = size != len(wanted)
    facts = []
    for edge, regs in sorted(incoming.items()):
        keys = sorted(k[1:] for k in regs & wanted if k.startswith("%"))
        index = f"some {stopped[edge]}" if edge in stopped else "none"
        if keys or edge in stopped:
            facts.append(f"(({json.dumps(edge[0])}, {json.dumps(edge[1])}), {json.dumps(keys)}, {index})")
    return dict(plan, flow="[" + ", ".join(facts) + "]", blockedEdges=len(stopped),
                edgePricing=True)


def moves(fn):
    """Expose nonvolatile moves without assuming disjoint source and destination.

    A single induction variable counts bytes already transferred. Within one
    object, read and write in descending order when the destination is higher.
    The zero-size bypass precedes pointer arithmetic.
    """
    stem = "move."
    names = str(fn["blocks"]) + str(fn["pnames"])
    while stem in names:
        stem += "."
    blocks, renamed = [], {}
    slot = fn.get("entry_slot")
    for label, body in fn["blocks"]:
        here, prefix = label, []
        for ins in body:
            if (ins.get("callee") != "llvm.memmove.p0.p0.i64" or ins.get("result") or
                    ins.get("indirect") or ins.get("bundles") or
                    ins["arg_tys"] != ["ptr", "ptr", "i64", "i1"] or ins["args"][-1] != "false" or
                    not all(re.fullmatch(r"[%@][-\w.$]+|-?\d+", a) for a in ins["args"][:3])):
                prefix.append(ins)
                continue
            dst, src, size, _ = ins["args"]
            base = stem + str(len(blocks))
            loop, done, key = base + ".loop", base + ".done", "%" + base
            pred = slot if here == "entry" and slot else "%" + here
            prefix.extend(map(rp.extract.parse_one_insn, [
                f"{key}.empty = icmp eq i64 {size}, 0",
                f"br i1 {key}.empty, label %{done}, label %{loop}"]))
            blocks.append((here, prefix))
            lines = [
                f"{key}.i = phi i64 [ 0, {pred} ], [ {key}.next, %{loop} ]",
                f"{key}.back = icmp ugt ptr {dst}, {src}",
                f"{key}.last = sub i64 {size}, 1",
                f"{key}.rev = sub i64 {key}.last, {key}.i",
                f"{key}.off = select i1 {key}.back, i64 {key}.rev, i64 {key}.i",
                f"{key}.in = getelementptr i8, ptr {src}, i64 {key}.off",
                f"{key}.value = load i8, ptr {key}.in, align 1",
                f"{key}.out = getelementptr i8, ptr {dst}, i64 {key}.off",
                f"store i8 {key}.value, ptr {key}.out, align 1",
                f"{key}.next = add nuw i64 {key}.i, 1",
                f"{key}.more = icmp ult i64 {key}.next, {size}",
                f"br i1 {key}.more, label %{loop}, label %{done}"]
            blocks.append((loop, list(map(rp.extract.parse_one_insn, lines))))
            here, prefix = done, []
        if here != label:
            renamed[slot if label == "entry" and slot else "%" + label] = "%" + here
        blocks.append((here, prefix))
    if not renamed:
        return
    for label, body in blocks:
        if not label.startswith(stem):
            for i, ins in enumerate(body):
                if ins["op"] == "phi":
                    body[i] = dict(ins, incoming=[(v, renamed.get(p, p)) for v, p in ins["incoming"]])
    return dict(fn, blocks=blocks)
