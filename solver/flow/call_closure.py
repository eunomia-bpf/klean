"""Close direct call chains of a snapshot of Clang LLVM IR.

  klean-solve flow calls --work-dir ir --json calls.json
  klean-solve flow calls --work-dir ir --link --json linked.json

Candidates are offered to Solver.Llvm.Symbolic.Closed.select in callee-first
order. The kernel decides which are kept: each reaches a return for all
arguments of the declared widths, and every call runs the body of a kept
definition. No contract or pack is read.

By default a callee comes from the caller's translation unit. With --link the
snapshot is also taken to be one link image: a call may bind to the only
non-local, non-replaceable definition of its name. A name which would denote
two definitions in one program rejects the caller. That binding is a premise
which the kernel does not check, so a function relying on it is reported as
ConditionallyMachineVerified and not as ClosedForProperty.

This filter only rejects input which the SSA emitter would not render
faithfully. It grants nothing.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

import forward
import scc_summary as graph
from cache import MEMORY_MIB, run_lean, shards
from summary import extract

PROPERTY = "LinkedReturn"
INTEGER = re.compile(r"i([1-9]|[1-5][0-9]|6[0-4])")
VALUE = re.compile(rf"%{extract.SYMBOL}|-?\d+|true|false|null")
REPLACEABLE = re.compile(r"\b(?:weak|weak_odr|linkonce|linkonce_odr|available_externally|common|extern_weak)\b")
LOCAL = re.compile(r"\b(?:internal|private)\b")
ALIAS = re.compile(rf"^@({extract.SYMBOL}) = [^\n]*?\b(?:alias|ifunc)\b", re.M)
MAX_PATHS = 1024
BINARY = ("add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "urem")


def integer(ty):
    return bool(INTEGER.fullmatch(str(ty or "")))


def word(ty):
    """Types carried as words. A pointer is only passed on, never accessed."""
    return ty == "ptr" or integer(ty)


def values(*items):
    return all(VALUE.fullmatch(str(v)) for v in items)


def supported(ins):
    """The operand types and spellings which the emitter preserves."""
    op = ins["op"]
    if op in BINARY:
        return integer(ins.get("ty")) and values(ins["lhs"], ins["rhs"])
    if op == "icmp":
        return word(ins.get("ty")) and values(ins["lhs"], ins["rhs"])
    if op == "freeze":
        return word(ins.get("ty")) and values(ins["v"])
    if op == "select":
        return word(ins.get("ty")) and values(ins["cond"], ins["t"], ins["f"])
    if op in ("zext", "sext", "trunc"):
        return integer(ins.get("from")) and integer(ins.get("to")) and values(ins["v"])
    if op == "phi":
        return word(ins.get("ty")) and values(*(v for v, _ in ins["incoming"]))
    return False


def paths(fn):
    """Count paths from the entry, or None for cycles and unsupported exits."""
    edges = {}
    for label, body in fn["blocks"]:
        if label in edges or not body:
            return None
        term = body[-1]
        if term["op"] == "br":
            edges[label] = [term["target"]]
        elif term["op"] == "cbr" and values(term["cond"]):
            edges[label] = [term["t"], term["f"]]
        elif term["op"] == "switch" and values(term["v"]):
            edges[label] = [term["default"], *(t for _, t in term["cases"])]
        elif term["op"] == "ret" and (term["v"] is None or values(term["v"])):
            edges[label] = []
        else:
            return None
        edges[label] = [t.lstrip("%") for t in edges[label]]
    if "entry" not in edges or any(t not in edges for row in edges.values() for t in row):
        return None
    count = {}
    for component in graph.tarjan(edges):
        label = component[0]
        if len(component) > 1 or label in edges[label]:
            return None
        count[label] = min(MAX_PATHS + 1, sum(count[t] for t in edges[label]) or 1)
    return count["entry"]


def definitions(text):
    """Keep each definition with its ABI and the ABI of each direct call."""
    attrs = dict(re.findall(r"^attributes (#\d+) = \{ (.*) \}$", text, re.M))
    for fn in extract.iter_functions(text):
        name = fn["name"]
        if not name:
            raise ValueError("unrecognized definition: " + fn["header"])
        head, _, rest = fn["header"].partition("@" + name + "(")
        end = extract.closing_paren(rest, 0)
        abi = graph.signature(head[7:].strip(), rest[:end]) if end is not None else None
        yield name, dict(fn=fn, abi=abi, replaceable=bool(REPLACEABLE.search(head)),
                         local=bool(LOCAL.search(head)), calls=graph.call_info(fn, attrs))


def screen(row, resolve):
    """Return the reason a definition cannot be offered, or its call sites.
    `resolve` maps a callee name to the identity and row of its definition."""
    fn, abi = row["fn"], row["abi"]
    if row["replaceable"]:
        return "replaceable-definition", None
    if abi is None or not all(word(t) or (i == 0 and t == "void")
                              for i, (t, _) in enumerate(abi[1:])):
        return "unsupported-signature", None
    count = paths(fn)
    if count is None:
        return "control-flow", None
    if count > MAX_PATHS:
        return "path-limit", None
    calls = [ins for _, body in fn["blocks"] for ins in body if ins["op"] == "call" and "site" not in ins]
    if any(ins["indirect"] for ins in calls):
        return "indirect-call", None
    if len(calls) != len(row["calls"]):
        return "call-shape", None
    sites = []
    for ins, (operand, signature, _) in zip(calls, row["calls"]):
        # The semantics evaluates these itself. There is no callee to bind.
        if forward.intrinsic(ins):
            if not values(*ins["args"]):
                return "unsupported-instruction", None
            continue
        target, callee = resolve(ins["callee"])
        if callee is None:
            return "external-call", None
        if (ins["operand"] != operand or signature is None or signature != callee["abi"]
                or not values(*ins["args"])):
            return "call-abi", None
        sites.append((ins, signature, target))
    for _, body in fn["blocks"]:
        for ins in body[:-1]:
            if ins["op"] != "call" and not supported(ins):
                return "unsupported-instruction", None
            if ins["op"] == "call" and "site" in ins:
                return "assembly", None
    return None, sites


def emit(fn, sites):
    """Render SSA, giving each call the checked return type of its callee."""
    from io import StringIO
    out = StringIO()
    extract.emit_lean_fn(out, fn)
    definition = out.getvalue().partition("\ndef asmSites_")[0]
    for ins, signature, _ in sites:
        old = extract.emit_insn(ins, fn.get("entry_slot"))
        ret = signature[1][0]
        ret = "none" if ret == "void" else "some " + extract.lean_ty(ret)
        new = old.replace("ret := some (Ty.i 64) }", f"ret := {ret} }}")
        definition = definition.replace(old, new)
    return definition


def exports(units, aliases):
    """The definitions a call in another unit may bind to."""
    defined = Counter(name for names in aliases.values() for name in names)
    found = {}
    for unit_name, unit in units.items():
        for name, row in unit.items():
            if not row["local"]:
                defined[name] += 1
                if not row["replaceable"]:
                    found[name] = (unit_name, name)
    return {name: key for name, key in found.items() if defined[name] == 1}


def screen_all(units, aliases, external):
    """Screen every definition and resolve the callees of those which pass."""
    sites, rejected = {}, {}
    for unit_name, unit in units.items():
        def resolve(name):
            if name in unit:
                return (unit_name, name), unit[name]
            key = None if name in aliases[unit_name] else external.get(name)
            return (key, units[key[0]][name]) if key else (None, None)

        for name, row in unit.items():
            reason, found = screen(row, resolve)
            if reason:
                rejected[unit_name, name] = reason
            else:
                sites[unit_name, name] = found
    return sites, rejected


def program(unit_name, unit, sites, order):
    """Collect one unit's candidates with the definitions they import, keeping
    one definition per name. Return them callee-first, with the own candidates
    which cannot be given such a program."""
    binding = {name: (unit_name, name) for name in unit}
    members, colliding = set(), []
    for name in unit:
        root = (unit_name, name)
        if root not in sites:
            continue
        seen, todo, added = set(), [root], {}
        while todo:
            key = todo.pop()
            if key in seen or key in members or key not in sites:
                continue
            seen.add(key)
            wanted = [key, *(target for _, _, target in sites[key])]
            if any(binding.get(t[1], added.get(t[1], t)) != t for t in wanted):
                colliding.append(root)
                break
            added.update((t[1], t) for t in wanted)
            todo += wanted[1:]
        else:
            members |= seen
            binding.update(added)
    return sorted(members, key=order.__getitem__), colliding


def imports(unit_name, rows_sites):
    """Names whose proof in this unit uses a definition from another one."""
    linked = set()
    for name, sites in rows_sites:
        if any(target[0] != unit_name or target[1] in linked for _, _, target in sites):
            linked.add(name)
    return linked


HEADER = """import Solver.Llvm.Symbolic.Closed
open Klean.Llvm Klean.Llvm.Symbolic.Closed
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""


def module(i, rows):
    names = [f"Unit{i}.fn_{extract.lean_symbol(name)}" for name, _, _ in rows]
    body = "\n".join(definition for _, definition, _ in rows)
    return f"namespace Unit{i}\n{body}\nend Unit{i}\ndef unit{i} : List Fn := [{', '.join(names)}]\n"


def select(units):
    """Ask the evaluator which candidates are kept. The answer is untrusted."""
    import os
    import subprocess
    from cache import LIB, ROOT
    code = HEADER + "".join(module(i, rows) for i, rows in enumerate(units))
    code += "".join(f'#eval IO.println (Lean.toJson ((select unit{i}).map (·.name))).compress\n'
                    for i in range(len(units)))
    done = subprocess.run(["lean", "-j1", f"-M{MEMORY_MIB}", "--stdin"], input="import Lean\n" + code,
                          text=True, capture_output=True, cwd=ROOT,
                          env=dict(os.environ, LEAN_PATH=str(LIB)))
    if done.returncode:
        raise ValueError("selection failed:\n" + done.stdout + done.stderr)
    return [json.loads(line) for line in done.stdout.splitlines()]


def replay(units, kept):
    """Kernel-check the exact selection and audit its closure theorem."""
    code = HEADER
    for i, (rows, names) in enumerate(zip(units, kept)):
        listed = "[" + ", ".join(json.dumps(n) for n in names) + "]"
        code += module(i, rows)
        code += (f"theorem names_{i} : (select unit{i}).map (·.name) = {listed} := by decide +kernel\n"
                 f"theorem cert_{i} : ∀ f ∈ select unit{i}, Returns (find (select unit{i})) f :=\n"
                 f"  verified unit{i}\n")
    run_lean(code, len(units), MEMORY_MIB)


def solve(files, link=False):
    report = dict(property=PROPERTY, linked=link, functions=[])
    reasons = Counter()
    units, aliases = {}, {}
    for unit_name, path in files:
        text = path.read_text()
        units[unit_name] = dict(definitions(text))
        aliases[unit_name] = set(ALIAS.findall(text))
    sites, rejected = screen_all(units, aliases, exports(units, aliases) if link else {})
    edges = {key: sorted({t for _, _, t in found if t in sites}) for key, found in sites.items()}
    order = {key: i for i, key in enumerate(k for component in graph.tarjan(edges) for k in component)}
    rendered = {}

    def render(key):
        if key not in rendered:
            rendered[key] = emit(units[key[0]][key[1]]["fn"], sites[key])
        return rendered[key]

    pending = []
    for unit_name, unit in units.items():
        keys, colliding = program(unit_name, unit, sites, order)
        rejected.update((key, "link-name-collision") for key in colliding)
        if keys:
            pending.append((unit_name, [(key, render(key), sites[key]) for key in keys]))
    for (unit_name, name), reason in rejected.items():
        reasons[reason] += 1
        report["functions"].append(dict(unit=unit_name, name=name, status=reason))
    closed = conditional = calling = sites_closed = 0
    for batch in shards(pending, 16):
        programs = [[(key[1], definition, found) for key, definition, found in rows]
                    for _, rows in batch]
        kept = select(programs)
        replay(programs, kept)
        for (unit_name, rows), names in zip(batch, kept):
            accepted = set(names)
            linked = imports(unit_name, [(key[1], found) for key, _, found in rows])
            for key, _, found in rows:
                if key[0] != unit_name:
                    continue
                name = key[1]
                status = "closed" if name in accepted else "not-closed"
                row = dict(unit=unit_name, name=name, status=status, calls=len(found))
                report["functions"].append(row)
                if name in accepted:
                    closed += 1
                    row["linked"] = name in linked
                    conditional += row["linked"]
                    calling += bool(found)
                    sites_closed += len(found)
                else:
                    reasons["not-closed"] += 1
    report["coverage"] = dict(Extracted=sum(map(len, units.values())), LocallyCertified=closed,
                              ConditionallyMachineVerified=closed,
                              ClosedForProperty=closed - conditional)
    report["closed_with_calls"] = calling
    report["closed_call_sites"] = sites_closed
    report["closed_over_linked_definitions"] = conditional
    report["rejected"] = dict(sorted(reasons.items()))
    return report


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    inputs = ap.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--work-dir", type=Path, help="snapshot of .ll translation units")
    inputs.add_argument("--ir", type=Path, help="one .ll translation unit")
    ap.add_argument("--link", action="store_true",
                    help="assume the snapshot is one link image and bind unique external calls")
    ap.add_argument("--json", type=Path)
    args = ap.parse_args(argv)
    files = ([(args.ir.name, args.ir)] if args.ir else
             [(p.relative_to(args.work_dir).as_posix(), p) for p in sorted(args.work_dir.rglob("*.ll"))])
    if not files:
        ap.error("no .ll files in input")
    report = solve(files, args.link)
    if args.json:
        args.json.write_text(json.dumps(report, indent=1))
    print(json.dumps({k: v for k, v in report.items() if k != "functions"}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
