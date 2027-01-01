"""Split a function's blocks on whether its SSA values are zero.

A caller which releases only after a successful try-acquisition is balanced,
but not on its control-flow graph alone. Each node here is a block together
with what the path so far determines about the values later branches and
returns depend on. An edge whose condition contradicts this is dropped.

A function whose net change is ambiguous also gets two variants, which keep
every node and edge and differ only in which nodes may return: one for a
nonzero result and one for a zero result. A caller picks one at the call and
thereby learns the result.

The split graph is part of the projection from LLVM IR. Lean replays its
counter effects; it does not check the splitting itself.
"""
import re

ZERO, NONZERO = "z", "nz"
COPIES = ("zext", "sext", "freeze")
EVALUATED = COPIES + ("trunc", "icmp", "xor", "and", "or", "select")


def constant(value):
    if value in ("false", "null", "zeroinitializer"):
        return ZERO
    if value == "true":
        return NONZERO
    if re.fullmatch(r"-?\d+", value or ""):
        return ZERO if int(value) == 0 else NONZERO
    return None


def known(value, env):
    return env.get(value) if value and value.startswith("%") else constant(value)


def flip(fact):
    return {ZERO: NONZERO, NONZERO: ZERO}.get(fact)


def is_expect(ins):
    return ins["op"] == "call" and (ins.get("callee") or "").startswith("llvm.expect.")


def operands(ins):
    op = ins["op"]
    if op in COPIES or op == "trunc":
        return [ins["v"]]
    if op in ("icmp", "xor", "and", "or"):
        return [ins["lhs"], ins["rhs"]]
    if op == "select":
        return [ins["cond"], ins["t"], ins["f"]]
    if op == "phi":
        return [v for v, _ in ins["incoming"]]
    if is_expect(ins):
        return ins["args"][:1]
    return []


def evaluate(ins, env):
    """What the operands' facts determine about an instruction's result."""
    op = ins["op"]
    if op in COPIES or is_expect(ins):
        return known(operands(ins)[0], env)
    if op == "trunc":
        return ZERO if known(ins["v"], env) == ZERO else None
    if op == "select":
        cond = known(ins["cond"], env)
        arms = [known(ins["t"], env), known(ins["f"], env)]
        if cond:
            return arms[cond == ZERO]
        return arms[0] if arms[0] == arms[1] else None
    if op not in ("icmp", "xor", "and", "or"):
        return None
    a, b = known(ins["lhs"], env), known(ins["rhs"], env)
    boolean = str(ins.get("ty")) == "i1"
    if op == "or":
        return NONZERO if NONZERO in (a, b) else ZERO if a == b == ZERO else None
    if op == "and":
        return ZERO if ZERO in (a, b) else NONZERO if boolean and a == b == NONZERO else None
    if op == "xor":
        if a == ZERO:
            return b
        if b == ZERO:
            return a
        return ZERO if boolean and a == b == NONZERO else None
    if ins["pred"] not in ("eq", "ne") or ins.get("unsupported_ptr_layout") or ZERO not in (a, b):
        return None
    other = b if a == ZERO else a
    if not other:
        return None
    equal = NONZERO if other == ZERO else ZERO
    return equal if ins["pred"] == "eq" else flip(equal)


def learn(env, name, fact, defs):
    """Assume a fact about a value. False means the path cannot happen."""
    if not name.startswith("%"):
        return constant(name) in (None, fact)
    if env.get(name, fact) != fact:
        return False
    env[name] = fact
    ins = defs.get(name)
    if ins is None:
        return True
    op = ins["op"]
    if op in ("zext", "sext", "freeze") or is_expect(ins):
        return learn(env, operands(ins)[0], fact, defs)
    if op == "xor" and str(ins.get("ty")) == "i1" and ins["rhs"] == "true":
        return learn(env, ins["lhs"], flip(fact), defs)
    if op == "icmp" and ins["pred"] in ("eq", "ne") and not ins.get("unsupported_ptr_layout"):
        equal = (fact == NONZERO) == (ins["pred"] == "eq")
        for x, y in ((ins["lhs"], ins["rhs"]), (ins["rhs"], ins["lhs"])):
            other = constant(y)
            if other and (equal or other == ZERO):
                return learn(env, x, other if equal else NONZERO, defs)
    return True


class Function:
    """The SSA facts of one definition, indexed like its summary blocks."""

    def __init__(self, fn):
        self.labels = {label: i for i, (label, _) in enumerate(fn["blocks"])}
        self.entry = fn.get("entry_slot")
        self.terms = [block[-1] if block else {"op": "unreachable"} for _, block in fn["blocks"]]
        self.phis = [[i for i in block if i["op"] == "phi"] for _, block in fn["blocks"]]
        self.defs = {i["result"]: i for _, block in fn["blocks"] for i in block
                     if i.get("result") and (i["op"] in EVALUATED + ("phi",) or is_expect(i))}
        # Only values which reach a branch or a return are worth remembering.
        todo = [t.get("cond") or t.get("v") for t in self.terms]
        self.relevant = set()
        while todo:
            name = todo.pop()
            if not name or not name.startswith("%") or name in self.relevant:
                continue
            self.relevant.add(name)
            if name in self.defs:
                todo += operands(self.defs[name])

    def block_of(self, ref):
        return 0 if ref == self.entry else self.labels[ref.lstrip("%")]

    def targets(self, b):
        term = self.terms[b]
        refs = [term[k] for k in ("target", "t", "f", "default") if k in term]
        refs += list(term.get("other", [])) + [ref for _, ref in term.get("cases", [])]
        return [self.block_of(ref) for ref in refs]

    def liveness(self, code):
        """Relevant values which are still used after each block entry."""
        uses, kills = [], []
        for b, steps in enumerate(code):
            use, kill = set(), {p["result"] for p in self.phis[b]}
            term = self.terms[b]
            for kind, item in [*steps, ("use", term.get("cond") or term.get("v"))]:
                names = operands(item) if kind == "def" else [item] if kind == "use" else []
                use |= {n for n in names if n in self.relevant and n not in kill}
                if kind == "def":
                    kill.add(item["result"])
            uses.append(use)
            kills.append(kill)
        live = [set(u) for u in uses]
        changed = True
        while changed:
            changed = False
            for b in reversed(range(len(code))):
                out = set()
                for j in self.targets(b):
                    out |= live[j]
                    out |= {v for p in self.phis[j] for v, pred in p["incoming"]
                            if self.block_of(pred) == b and v in self.relevant}
                new = uses[b] | (out - kills[b])
                if new != live[b]:
                    live[b], changed = new, True
        return live

    def edges(self, b, env):
        """Feasible successors, each with what taking it establishes."""
        term = self.terms[b]
        if term["op"] == "cbr":
            found = []
            for ref, fact in ((term["t"], NONZERO), (term["f"], ZERO)):
                branch = dict(env)
                if learn(branch, term["cond"], fact, self.defs):
                    found.append((self.block_of(ref), branch))
            return found
        if term["op"] == "switch":
            zero = any(value == 0 for value, _ in term["cases"])
            found = []
            for value, ref in [*term["cases"], (None, term["default"])]:
                branch = dict(env)
                if value is None:
                    fact = NONZERO if zero else None
                else:
                    fact = ZERO if value == 0 else NONZERO
                if fact is None or learn(branch, term["v"], fact, self.defs):
                    found.append((self.block_of(ref), branch))
            return found
        return [(j, env) for j in self.targets(b)]

    def split(self, code, variants, limit):
        """Return summary blocks over (block, facts), or None above the limit.

        `code[b]` lists the block's actions, value definitions and other
        results in order. `variants` maps a callee to its (nonzero, zero)
        variants."""
        live = self.liveness(code)
        nodes, index, todo = [], {}, []

        def node(acts=()):
            if len(nodes) >= limit:
                raise OverflowError
            nodes.append(dict(acts=list(acts), succ=[], ret=False, result=None))
            return len(nodes) - 1

        def enter(b, env):
            key = b, tuple(sorted(env.items()))
            if key not in index:
                index[key] = node()
                todo.append((b, env, index[key]))
            return index[key]

        def run(b, env, at, start):
            block = nodes[at]
            for pos in range(start, len(code[b])):
                kind, item = code[b][pos]
                if kind == "def":
                    env.pop(item["result"], None)
                    fact = evaluate(item, env)
                    if fact and item["result"] in self.relevant:
                        env[item["result"]] = fact
                elif kind == "value":
                    env.pop(item, None)
                else:
                    act, result = item
                    env.pop(result, None)
                    if act[0] == "call" and act[1] in variants and result in self.relevant:
                        for fact, callee in zip((NONZERO, ZERO), variants[act[1]]):
                            arm = node([("call", callee)])
                            block["succ"].append(arm)
                            run(b, {**env, result: fact}, arm, pos + 1)
                        return
                    block["acts"].append(act)
            term = self.terms[b]
            if term["op"] == "ret":
                block["ret"], block["result"] = True, known(term.get("v"), env)
                return
            for j, out in self.edges(b, env):
                # Phis read the predecessor's values in parallel.
                phis = {p["result"] for p in self.phis[j]}
                values = {p["result"]: known(v, out) for p in self.phis[j]
                          for v, pred in p["incoming"] if self.block_of(pred) == b}
                kept = {k: v for k, v in out.items() if k in live[j] and k not in phis}
                kept.update((k, v) for k, v in values.items() if v and k in self.relevant)
                succ = enter(j, kept)
                if succ not in block["succ"]:
                    block["succ"].append(succ)

        try:
            enter(0, {})
            while todo:
                b, env, at = todo.pop()
                run(b, dict(env), at, 0)
        except (OverflowError, RecursionError):
            return None
        return nodes


def restrict(blocks, fact):
    """The variant of a split graph whose result may have the given fact."""
    return [dict(b, ret=b["ret"] and b["result"] in (None, fact)) for b in blocks]
