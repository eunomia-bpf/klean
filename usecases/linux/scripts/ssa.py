"""Share one identity check, SSA emission and audited replay across properties."""
from collections import Counter
from contextlib import ExitStack
import fcntl
from hashlib import sha1, sha256
from io import StringIO
import json
import re
from urllib.parse import quote

import cache
import reduced_product as rp
import scc_summary
import forward
from forward import intrinsic
from summary import extract

PROPERTIES = {
    "read_only": ("ReadOnly", "no RAM or MMIO writes by the executing LLVM CPU"),
    "step_bounds": ("StepBound", "upper bound on steps by the executing LLVM CPU"),
    "defined_stores": ("DefinedStores", "no poison shared stores by the executing LLVM CPU"),
    "access_order": ("AccessOrder", "no LLVM read by the issuing CPU after a RAM or MMIO write"),
}
# Reported inside the named property, with separate receipts: the machine differs.
RETURNING = {"returning_" + k: k for k in ("read_only", "step_bounds", "defined_stores", "access_order")}
# Slot accesses and markers run on frame memory, so these rows use another machine.
# Only functions that no ordinary search proposes, so no row overlaps.
PRIVATE = {"private_read_only": ("read_only", False),
           "private_access_order": ("access_order", False),
           "private_returning_read_only": ("read_only", True),
           "private_returning_access_order": ("access_order", True)}
# Write exclusion over read-only inline assembly, conditional on instruction binding.
TEMPLATES = "template_read_only"
# Cyclic functions, so no row overlaps the acyclic step-bound search.
LOOPS = "loop_step_bounds"
X86_LIB = cache.ROOT / ".lake/packages/x86lean/.lake/build/lib/lean"
# Linked inline bindings also import Arm.Exec and CompCert.Cfrontend.Csyntax.
TEMPLATE_LIBS = (X86_LIB, cache.ROOT / ".lake/packages/lnsym/.lake/build/lib/lean",
                 cache.ROOT / ".lake/packages/compcertlean/compcert-port/.lake/build/lib/lean")
RETURNING_CLAIMS = {
    "read_only": ("no RAM or MMIO writes by own steps; callee writes excluded", "ReadOnly"),
    "step_bounds": ("upper bound on own steps; each returning call counts once, callee steps excluded",
                    "StepBound"),
    "defined_stores": ("no poison shared stores by own steps; callee stores excluded",
                       "DefinedStores"),
    "access_order": ("no own read after an own RAM or MMIO write; callee accesses excluded",
                     "AccessOrder"),
}


SCALAR = {"add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "sdiv",
          "urem", "srem", "icmp", "select", "zext", "sext", "trunc", "gep", "load",
          "alloca", "phi", "freeze"}


def lowered(fn):
    """Accept pointer casts and checked arithmetic that the emitter models.

    A cast can lose pointer provenance, so only properties that hold for every
    register value may use this. A field read counts only on a checked pair.
    """
    pairs = {i["result"] for _, ins in fn["blocks"] for i in ins
             if i["op"] == "call" and "checked" in i}
    pairs |= {i["result"] for _, ins in fn["blocks"] for i in ins
             if i["op"] == "insertvalue" and "idx" in i and i["v"] in pairs}

    def accepts(ins):
        if "pointer_bits" in ins:
            return True
        if ins["op"] == "call":
            return "checked" in ins
        return (ins["op"] in ("extractvalue", "insertvalue")
                and "idx" in ins and ins["v"] in pairs)

    return accepts


def read_only_candidate(fn, *, calls=False):
    """Restrict search to operations with an explicit SSA emitter."""
    terms = {"ret", "br", "cbr", "switch", "unreachable"}
    blocks = fn["blocks"]
    modelled = lowered(fn)
    return (bool(blocks) and blocks[0][0] == "entry" and
            all(ins and ins[-1]["op"] in terms and
                all(i["op"] in SCALAR or intrinsic(i) or modelled(i) or calls and may_return(i)
                    for i in ins[:-1])
                for _, ins in blocks))


def barrier(ins):
    """Mirror SSA.external: a blank assembly template executes no instruction."""
    return ins["op"] == "call_asm" and all(c in " \t\r\n" for c in ins["text"])


def external_call(ins):
    """A call with no scalar evaluator: only the returning-call machine resumes it."""
    return barrier(ins) or ins["op"] == "call" and "checked" not in ins and not intrinsic(ins)


# Mirror SSA.writeFree.
WRITE_FREE = {"llvm.returnaddress", "llvm.frameaddress.p0", "llvm.prefetch.p0", "llvm.trap",
              "llvm.debugtrap", "llvm.ubsantrap", "llvm.donothing"}


def may_return(ins):
    """Mirror SSA.external: inline assembly and other intrinsics act for the caller."""
    name = ins.get("callee") or "llvm."
    return barrier(ins) or (external_call(ins) and bool(
        ins.get("indirect") or not name.startswith("llvm.") or name in WRITE_FREE))


READ_LOADS = {"movb", "movw", "movl", "movq"}
READ_SCANS = {m + s for m in ("tzcnt", "lzcnt", "popcnt", "bsf", "bsr") for s in ("", "w", "l", "q")}
SLOT = re.compile(r"\$(?:\d|\{\d:[A-Za-z]\})")


GPR = re.compile(r"%(?:[re]?(?:[abcd]x|[sd]i|[bs]p)|[abcd]l|[sd]il|[bs]pl|r(?:[89]|1[0-5]))")
CC = "o no b c nae ae nb nc e z ne nz be na a nbe s ns p pe np po l nge ge nl le ng g nle".split()


def read_instruction(text):
    words = [w for w in re.split(r"[ ,\t]", text) if w]
    if len(words) == 1:
        return words[0] in {"pause", "nop", "endbr64", "ud2", "cbw", "cwde", "cdqe", "cwd",
                            "cdq", "cqo", "cltd", "cqto", "cltq"}
    if len(words) == 2:
        op, dst = words
        return bool(GPR.fullmatch(dst) and (re.fullmatch(r"(neg|not|inc|dec)[bwlq]?", op)
                                            or op.startswith("set") and op[3:] in CC))
    if len(words) != 3:
        return False
    op, src, dst = words
    reg = GPR.fullmatch(dst)
    if not (reg or SLOT.fullmatch(dst)):
        return False
    if op in READ_LOADS and src[:4] in ("%fs:", "%gs:") and SLOT.fullmatch(src[4:]):
        return True
    value = SLOT.fullmatch(src) or GPR.fullmatch(src)
    if op in {"lea", "leal", "leaq"}:
        return bool(value or src in {"0(%rip)", "(%rip)", "${1:c}(%rip)"})
    return bool(value and (op in READ_SCANS or re.fullmatch(r"(cmp|test)[bwlq]?|bt[wlq]?", op)
                           or op.startswith("cmov") and op[4:] in CC
                           or re.fullmatch(r"mov[zs](b[wlq]|w[lq])|movslq", op)
                           or reg and re.fullmatch(r"(mov[bwlq]|(and|or|xor|add|sub|adc|sbb)[bwlq]?)", op)))


def read_template(ins):
    """Mirror Isa.ReadTemplate.kind. Lean decides; this only selects proposals."""
    if ins["op"] != "call_asm":
        return False
    text = ins["text"].replace("\\09", "\t")
    return all(map(read_instruction, re.split(r";|\n|\\0[Aa]", text)))


def template_candidate(fn):
    """Functions the returning search rejects only for their read templates."""
    terms = {"ret", "br", "cbr", "switch", "unreachable"}
    blocks = fn["blocks"]
    modelled = lowered(fn)
    return (bool(blocks) and blocks[0][0] == "entry" and
            any(read_template(i) for _, ins in blocks for i in ins) and
            all(ins and ins[-1]["op"] in terms and
                all(i["op"] in SCALAR or intrinsic(i) or modelled(i) or may_return(i)
                    or read_template(i) for i in ins[:-1])
                for _, ins in blocks))


def calls_out(fn):
    return any(external_call(i) for _, ins in fn["blocks"] for i in ins)


def step_plan(fn, *, calls=False):
    """Propose longest-path budgets for scalar CFGs, optionally with returning calls."""
    body = SCALAR | {"store"} | ({"call"} if calls else set())
    cfg = []
    modelled = lowered(fn)
    for label, ins in fn["blocks"]:
        if not ins or any(
                i["op"] not in body and not intrinsic(i) and not modelled(i) for i in ins[:-1]):
            return None
        last = ins[-1]
        op = last["op"]
        if op not in ("br", "cbr", "switch", "ret", "unreachable"):
            return None
        # emit_block inserts a truncation before narrow register switches.
        narrow = op == "switch" and int(last["ty"][1:]) < 64 and last["v"].startswith("%")
        cfg.append((label, len(ins) + int(narrow), rp.successors(last)))
    if not any(b == "entry" for b, _, _ in cfg):
        return None
    if bound := scc_summary.rank_blocks(cfg, [], {}):
        return dict(bound[0]), bound[1]
    return None


def returning_step_plan(fn):
    """Only functions outside the call-free search, so the two rows never overlap."""
    if calls_out(fn):
        return step_plan(fn, calls=True)
    return None


def loop_step_plan(fn):
    """Budgets for call-free loops whose edge certificates Lean can check directly."""
    plan = forward.solve(fn).get("StepBound")
    # An acyclic graph yields a (ranks, limit) pair, which step_plan covers.
    return plan if isinstance(plan, dict) else None


def store_sources(fn, *, calls=False):
    """Infer a register invariant backwards from every store, including loop bodies."""
    if not fn["blocks"] or fn["blocks"][0][0] != "entry":
        return None
    # Only the exact tail recognized by DefinedStores.guarded can remove
    # a read premise. Lean checks the same operands on the emitted block.
    guarded = set()
    for _, body in fn["blocks"]:
        if len(body) >= 3:
            load, cmp, term = body[-3:]
            if (load["op"] == "load" and cmp["op"] == "icmp" and term["op"] == "cbr"
                    and load["result"] in (cmp["lhs"], cmp["rhs"])
                    and cmp["result"] == term["cond"]):
                guarded.add(load["result"])
    definitions, work = {}, []
    counts = Counter()
    for _, _, ins in extract.instructions(fn):
        op = ins["op"]
        counts[op] += 1
        if op in ("callbr", "invoke", "extram") or (
                op in ("call", "call_asm") and not intrinsic(ins) and "checked" not in ins
                and not (calls and may_return(ins))):
            return None
        if ins.get("result"):
            definitions[ins["result"]] = ins
        if op == "store":
            match = re.match(r"store (?:volatile )?(?:i\d+|ptr) ([%@\w.$-]+), ptr ", ins["raw"])
            if not match or "Val.undef" in extract.emit_insn(ins):
                return None
            work.append(match[1])
    if not work:
        return None
    names = set()
    reads = False
    while work:
        v = work.pop()
        if not v or extract.lean_val(v) in ("Val.undef", "Val.poison"):
            return None
        if not v.startswith("%") or v in names:
            continue
        names.add(v)
        ins = definitions.get(v)
        if ins is None:
            if v not in fn["pnames"]:
                return None
        elif ins["op"] == "load":
            reads |= v not in guarded
        elif ins["op"] == "phi" and all(not arg.startswith("%") for arg, _ in ins["incoming"]):
            work.extend(arg for arg, _ in ins["incoming"])
        elif any(ins.get("flags", {}).values()):
            return None
        elif ins["op"] in ("icmp", "and", "or", "xor", "add", "sub", "mul"):
            work.extend([ins["lhs"], ins["rhs"]])
        elif ins["op"] == "select":
            work.extend([ins["cond"], ins["t"], ins["f"]])
        elif ins["op"] in ("zext", "sext", "trunc"):
            work.append(ins["v"])
        elif ins["op"] == "gep":
            work.append(ins["base"])
            work.extend(index for _, index in ins["steps"])
        elif ins["op"] != "freeze":
            return None
    return sorted(v[1:] for v in names), reads, counts


def access_plan(fn, *, calls=False):
    """Propagate the possibility of a prior store to a fixed point at joins and loops."""
    edges, loads, pending = {}, set(), []
    counts = Counter()
    for label, body in fn["blocks"]:
        if label in edges or not body or body[-1]["op"] not in ("br", "cbr", "switch", "ret", "unreachable"):
            return None
        stored = False
        for ins in body[:-1]:
            op = ins["op"]
            if (op in ("call", "call_asm", "extram", "invoke", "callbr") and not intrinsic(ins)
                    and not (calls and may_return(ins))):
                return None
            if op == "load":
                if stored:
                    return None
                loads.add(label)
            elif op == "store":
                stored = True
            counts[op] += 1
        edges[label] = rp.successors(body[-1])
        if stored:
            pending.extend(edges[label])
    if ("entry" not in edges or not loads or not counts["store"]
            or any(t not in edges for row in edges.values() for t in row)):
        return None
    marked = set()
    while pending:
        label = pending.pop()
        if label in loads:
            return None
        if label not in marked:
            marked.add(label)
            pending.extend(edges[label])
    return sorted(marked), counts


def plans(fn):
    """Search independently. A failed proposal gives no evidence for another property."""
    result = {}
    if read_only_candidate(fn):
        result["read_only"] = {}
    if bound := step_plan(fn):
        ranks, limit = bound
        result["step_bounds"] = dict(ranks=ranks, limit=limit)
    elif loop := loop_step_plan(fn):
        result[LOOPS] = loop
    if sources := store_sources(fn):
        keys, reads, counts = sources
        result["defined_stores"] = dict(registers=keys, loads=counts["load"], stores=counts["store"],
                                        residual=["softwareContract"] if reads else [])
    if order := access_plan(fn):
        marked, counts = order
        result["access_order"] = dict(marked=marked, loads=counts["load"], stores=counts["store"])
    return result


def returning_plans(fn):
    """Functions with an external call, so no row overlaps its call-free one."""
    result = {}
    if template_candidate(fn):
        result["template_read_only"] = {"residual": ["binaryBinding"]}
    if not calls_out(fn):
        return result
    if read_only_candidate(fn, calls=True):
        result["returning_read_only"] = {}
    if bound := returning_step_plan(fn):
        result["returning_step_bounds"] = dict(ranks=bound[0], limit=bound[1])
    # Only propose an empty ledger across returns. A callee may leave both
    # memory and its own result arbitrary, even for a previously read address.
    if (sources := store_sources(fn, calls=True)) and not sources[1]:
        keys, _, counts = sources
        result["returning_defined_stores"] = dict(registers=keys, loads=counts["load"],
                                                  stores=counts["store"])
    if order := access_plan(fn, calls=True):
        marked, counts = order
        result["returning_access_order"] = dict(marked=marked, loads=counts["load"],
                                                stores=counts["store"])
    return result


MARKERS = ("llvm.lifetime.start", "llvm.lifetime.end")


def slot_pointer(ins):
    """The register a load, store or lifetime marker names as its address."""
    op, raw = ins["op"], ins.get("raw", "")
    if op == "load":
        found = re.match(r"load (?:volatile )?i\d+, ptr (%[\w.$-]+)", raw)
    elif op == "store":
        found = re.match(r"store (?:volatile )?i\d+ [^,]+, ptr (%[\w.$-]+)", raw)
    elif op == "call" and (ins.get("callee") or "").startswith(MARKERS):
        return ins["args"][-1] if ins.get("args") else None
    else:
        return None
    return found and found[1]


def mentions(ins):
    """Every register in any operand field. Calls carry operands outside `raw`."""
    pending = [v
               for k, v in ins.items() if k != "result"]
    while pending:
        v = pending.pop()
        if isinstance(v, str):
            yield from re.findall(r"%[\w.$-]+", v)
        elif isinstance(v, dict):
            pending.extend(v.values())
        elif isinstance(v, (list, tuple)):
            pending.extend(v)


def without_slots(fn):
    """Mirror PrivateSlot.erase, or None when there is nothing to erase.

    Lean decides; this only selects proposals. A slot is kept only when no
    instruction mentions it other than as the address of an erased one.
    """
    body = [ins for _, _, ins in extract.instructions(fn)]
    definitions = Counter(i["result"] for i in body if i.get("result"))
    slots = {i["result"] for i in body if i["op"] == "alloca" and definitions[i["result"]] == 1
             and i["result"][1:] not in fn["pnames"] and i["result"] not in fn["pnames"]}
    for ins in body:
        if not slots:
            return None
        slots -= set(mentions(ins)) - {slot_pointer(ins)}
    blocks = [(label, [i for i in ins if slot_pointer(i) not in slots]) for label, ins in fn["blocks"]]
    return dict(fn, blocks=blocks) if blocks != fn["blocks"] else None


def private_plans(fn, proposed, returns_twice):
    """Propose the slot checks for properties the ordinary searches leave out."""
    erased = without_slots(fn)
    if erased is None:
        return {}
    result = {}
    for key, (base, returning) in PRIVATE.items():
        if base in proposed or "returning_" + base in proposed or (returning and returns_twice):
            continue
        if base == "read_only":
            if TEMPLATES in proposed or calls_out(erased) != returning:
                continue
            if read_only_candidate(erased, calls=returning):
                result[key] = {}
        elif calls_out(erased) == returning and (order := access_plan(erased, calls=returning)):
            marked, counts = order
            result[key] = dict(marked=marked, loads=counts["load"], stores=counts["store"])
    return result


def candidates(work, build, pack, inventory):
    data = extract.read_pack(pack)
    rules = extract.asm_global_rules(data["asm_globals"]) if "asm_globals" in data else {}
    pending = inventory.copy()
    for unit, path in cache.inputs(work / "ir", build):
        source = path.read_text()
        # The return model does not cover a call that returns more than once.
        returns_twice = re.search(r"\breturns_twice\b", source) is not None
        for fn in extract.iter_functions(source, asm_rules=rules):
            key = quote(fn["name"], safe="$") + "@" + unit
            ir_hash = sha1(extract.canon_fn(fn).encode()).hexdigest()[:16]
            if pending.pop(key, None) != ir_hash:
                raise ValueError("SSA identity mismatch: " + key)
            proposed = plans(fn) | ({} if returns_twice else returning_plans(fn))
            if not returns_twice and (plan := rp.store_plan(fn)):
                proposed["reduced_stores"] = plan
            proposed |= private_plans(fn, proposed, returns_twice)
            if not proposed:
                continue
            out = StringIO()
            extract.emit_lean_fn(out, fn)
            definition, marker, _ = out.getvalue().partition("\ndef asmSites_")
            # Only the reduced store proof excludes effects inside arbitrary
            # assembly calls. Every other proposal still requires a barrier,
            # except read templates of a proposal that checks them.
            if not marker or (proposed.keys() - {"reduced_stores"} and any(
                    "site" in i and not barrier(i)
                    and not (TEMPLATES in proposed and read_template(i))
                    for _, _, i in extract.instructions(fn))):
                raise ValueError("unexpected assembly in SSA replay: " + key)
            if "Instr.extram " in definition:
                continue
            if extract.UNSUPPORTED in definition:
                proposed.pop(LOOPS, None)
            if "Val.undef" in definition:
                proposed.pop("access_order", None)
                proposed.pop("returning_access_order", None)
                proposed.pop("private_access_order", None)
                proposed.pop("private_returning_access_order", None)
            if proposed:
                row = dict(unit=unit, name=fn["name"], blocks=len(fn["blocks"]), ir_hash=ir_hash,
                           definition_sha256=sha256(definition.encode()).hexdigest())
                yield row, definition, proposed
    if pending:
        raise ValueError("incomplete SSA replay")


def certificate(i, name, key, plan):
    if key == TEMPLATES:
        return (f"theorem cert_{i} : Solver.EndToEnd.ReadOnly.VerifiedTemplates {name} :=\n"
                "  Solver.EndToEnd.ReadOnly.verifiedTemplates (by decide +kernel)\n")
    if key in PRIVATE:
        return private_certificate(i, name, key, plan)
    if key == LOOPS:
        return forward.statement(i, name, "StepBound", plan)
    if key == "reduced_stores":
        return rp.store_theorem(i, name, plan)
    base = RETURNING.get(key, key)
    module = "Solver.EndToEnd." + PROPERTIES[base][0]
    verified, theorem = (("VerifiedReturning", "verifiedReturning") if key in RETURNING
                         else ("Verified", "verified"))
    args = proof = ""
    if base == "step_bounds":
        ranks = ", ".join(f"({json.dumps(k)}, {v})" for k, v in plan["ranks"].items())
        args = f' [{ranks}] {plan["limit"]}'
    elif key == "returning_defined_stores":
        proof = f' (keys := {json.dumps(plan["registers"])})'
    elif key == "defined_stores":
        loads = "true" if plan["residual"] else "false"
        args = f' {{ keys := {json.dumps(plan["registers"])}, loads := {loads} }}'
    elif base == "access_order":
        proof = f' (m := {json.dumps(plan["marked"])})'
    return (f"theorem cert_{i} : {module}.{verified} {name}{args} :=\n"
            f"  {module}.{theorem}{proof} (by decide +kernel)\n")


def private_certificate(i, name, key, plan):
    base, returning = PRIVATE[key]
    suffix = "Returning" if returning else ""
    machine = "Solver.EndToEnd.PrivateSlot." + ("returning" if returning else "machine")
    if base == "read_only":
        accepts = "acceptsReturning" if returning else "accepts"
        return (f"theorem cert_{i} : Solver.EndToEnd.PrivateSlot.WritesExcluded {machine}\n"
                f"    (fun st => Solver.EndToEnd.ReadOnly.{accepts} st) {name} :=\n"
                f"  Solver.EndToEnd.PrivateSlot.readOnly_verified{suffix} (by decide +kernel)\n")
    return (f"theorem cert_{i} : Solver.EndToEnd.PrivateSlot.ReadsFirst {machine} {name} :=\n"
            f"  Solver.EndToEnd.PrivateSlot.readsFirst_verified{suffix} "
            f"(m := {json.dumps(plan['marked'])}) (by decide +kernel)\n")


def check(batch, guard=None):
    code = [f"import Solver.Flow.{m}\n" for m, _ in PROPERTIES.values()]
    code.append(rp.HEADER)
    templates = any(TEMPLATES in proposed for _, _, proposed in batch)
    if templates:
        code.insert(len(code) - 1, "import Solver.EndToEnd.AsmReadOnly\n")
    if any(LOOPS in proposed for _, _, proposed in batch):
        code.insert(len(code) - 1, "import Solver.Certificate.InductiveBound\n")
    if any(PRIVATE.keys() & proposed.keys() for _, _, proposed in batch):
        code.insert(len(code) - 1, "import Solver.EndToEnd.PrivateSlot\n")
    count = 0
    for i, (row, definition, proposed) in enumerate(batch):
        code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n")
        name = f'Input{i}.fn_{extract.lean_symbol(row["name"])}'
        for key, plan in proposed.items():
            code.append(certificate(count, name, key, plan))
            count += 1
    libs = TEMPLATE_LIBS if templates else ()
    if guard is None:
        return cache.run_lean("".join(code), count, cache.MEMORY_MIB, libs)
    fcntl.flock(guard, fcntl.LOCK_EX)
    try:
        cache.run_lean("".join(code), count, cache.MEMORY_MIB, libs)
    finally:
        fcntl.flock(guard, fcntl.LOCK_UN)


def tiers(total, counts):
    if not 0 <= counts["closed"] <= counts["checked"] <= total:
        raise ValueError("inconsistent SSA counts")
    return dict(Extracted=total, LocallyCertified=counts["checked"],
                ConditionallyMachineVerified=counts["checked"], ClosedForProperty=counts["closed"])


def replay(work, build, pack, lock, inventory, units):
    paths = {k: work / (k.replace("_", "-") + ".jsonl")
             for k in [*PROPERTIES, *RETURNING, *PRIVATE, "reduced_stores", TEMPLATES, LOOPS]}
    totals = {k: Counter() for k in paths}
    with ExitStack() as stack, lock.open("a") as guard:
        streams = {k: stack.enter_context(p.open("w")) for k, p in paths.items()}
        inputs = candidates(work, build, pack, inventory["function_hashes"])
        for batch in cache.shards(inputs, 32):
            check(batch, guard)
            for row, _, proposed in batch:
                for key, plan in proposed.items():
                    receipt = dict(row, residual=[])
                    receipt.update(plan)
                    scope = units[row["unit"]].setdefault(key, Counter())
                    for counts in (totals[key], scope):
                        counts["checked"] += 1
                        if not receipt["residual"]:
                            counts["closed"] += 1
                    print(json.dumps(receipt, sort_keys=True), file=streams[key])
    result = {key: dict(property=title, unit="emitted SSA function",
                      theorem=f"Solver.EndToEnd.{module}.verified",
                      machine="Klean.Llvm.Effect.Hardware.machine",
                      tiers=tiers(inventory["functions_extracted"], totals[key]),
                      receipts_sha256=sha256(paths[key].read_bytes()).hexdigest())
            for key, (module, title) in PROPERTIES.items()}
    result["defined_stores"]["reduced_product"] = rp.store_report(
        inventory["functions_extracted"], totals["reduced_stores"]["closed"])
    result["defined_stores"]["reduced_product"]["receipts_sha256"] = sha256(
        paths["reduced_stores"].read_bytes()).hexdigest()
    for key, base in RETURNING.items():
        title, module = RETURNING_CLAIMS[base]
        result[base]["returning_calls"] = dict(
            property=title, theorem=f"Solver.EndToEnd.{module}.verifiedReturning",
            machine="Solver.EndToEnd.Dispatch.returning",
            tiers=tiers(inventory["functions_extracted"], totals[key]),
            receipts_sha256=sha256(paths[key].read_bytes()).hexdigest())
    for key, (base, returning) in PRIVATE.items():
        module = PROPERTIES[base][0]
        theorem = "readOnly" if base == "read_only" else "readsFirst"
        claim = RETURNING_CLAIMS[base][0] if returning else PROPERTIES[base][1]
        result[base]["private_slots_returning" if returning else "private_slots"] = dict(
            property=claim + "; non-escaping stack slots are frame storage",
            theorem=f"Solver.EndToEnd.PrivateSlot.{theorem}_verified" + ("Returning" if returning else ""),
            machine="Solver.EndToEnd.PrivateSlot." + ("returning" if returning else "machine"),
            tiers=tiers(inventory["functions_extracted"], totals[key]),
            receipts_sha256=sha256(paths[key].read_bytes()).hexdigest())
    result["step_bounds"]["loops"] = dict(
        property="upper bound on steps by the executing LLVM CPU, functions with ranked loops",
        theorem="Solver.Certificate.LoopBound.Verified",
        machine="Klean.Llvm.Effect.Hardware.machine",
        tiers=tiers(inventory["functions_extracted"], totals[LOOPS]),
        receipts_sha256=sha256(paths[LOOPS].read_bytes()).hexdigest())
    result["read_only"]["read_templates"] = dict(
        property="no RAM or MMIO writes by own steps and recognized read templates; "
                 "callee writes excluded",
        theorem="Solver.EndToEnd.ReadOnly.verifiedTemplates",
        machine="Solver.EndToEnd.ReadOnly.templated",
        residual=["binaryBinding"],
        tiers=tiers(inventory["functions_extracted"], totals[TEMPLATES]),
        receipts_sha256=sha256(paths[TEMPLATES].read_bytes()).hexdigest())
    return result
