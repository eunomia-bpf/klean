#!/usr/bin/env python3
"""Write exclusion for functions with direct calls, callee execution included.

The search binds direct calls to emitted definitions and keeps the functions
whose whole call tree stores nothing. Each batch is checked by
Solver.CallGraph.ReadOnly.verified, which executes the callee bodies. The
binding of symbol names to definitions is an input, like extraction.

A second search also admits blank assembly templates and the read templates of
Solver.Isa.ReadTemplate. Its certificates keep the binaryBinding premise of
Solver.CallGraph.ReadOnly.verifiedTemplates and have separate receipts.
"""
import argparse
import fcntl
import json
from hashlib import sha1, sha256
from io import StringIO
from pathlib import Path
import re
import shlex
import subprocess
import sys
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / "extractor/llvm"), str(ROOT / "solver/flow")]
import cache
import extract
import ssa

THEOREM = "Solver.CallGraph.ReadOnly.verified"
PROPERTY = "no RAM or MMIO writes by own steps or by the steps of any callee"
TEMPLATES = "Solver.CallGraph.ReadOnly.verifiedTemplates"
DEFINE = re.compile(r'^define\s([^@]*)@("[^"]*"|[\w.$-]+)\(', re.M)
WEAK = {"weak", "weak_odr", "linkonce", "linkonce_odr", "available_externally", "common"}


def linkage(source):
    result = {}
    for match in DEFINE.finditer(source):
        words = set(match[1].split())
        result[match[2].strip('"')] = ("local" if words & {"internal", "private"}
                                       else "weak" if words & WEAK else "strong")
    return result


def linked_units(build):
    """Sources whose object is a member of vmlinux.a. The linker takes every
    member, so a strong definition there is the only one in the image."""
    archive = build / "vmlinux.a"
    if not archive.is_file():
        return set()
    names = subprocess.check_output(["ar", "t", archive.name], cwd=build, text=True)
    members = {(build / name).resolve() for name in names.splitlines()}
    result = set()
    for entry in json.loads((build / "compile_commands.json").read_text()):
        words = entry.get("arguments") or shlex.split(entry["command"])
        output = entry.get("output") or next(
            (words[i + 1] for i, word in enumerate(words[:-1]) if word == "-o"), None)
        if output and (Path(entry["directory"]) / output).resolve() in members:
            result.add(entry["file"])
    return result


def quiet_asm(ins):
    """Mirror ReadOnly.quietAsm. Lean decides; this only selects proposals."""
    return ssa.barrier(ins) or ssa.read_template(ins)


def direct_calls(fn):
    """Callee names, or None if the function is outside this search.

    Quiet templates are not calls. The caller records their presence.
    """
    stripped = dict(fn, blocks=[(label, [i for i in ins if not quiet_asm(i)])
                                for label, ins in fn["blocks"]])
    if not ssa.read_only_candidate(stripped, calls=True):
        return None
    calls = [i for _, ins in stripped["blocks"] for i in ins if ssa.external_call(i)]
    if any(i["op"] != "call" or i.get("indirect") or not i.get("callee")
           or i["callee"].startswith("llvm.") for i in calls):
        return None
    return sorted({i["callee"] for i in calls})


def collect(work, build, pack, inventory):
    data = extract.read_pack(pack)
    rules = extract.asm_global_rules(data["asm_globals"]) if "asm_globals" in data else {}
    functions = {}
    for unit, path in cache.inputs(work / "ir", build):
        source = path.read_text()
        # The machine resumes a call at most once.
        if re.search(r"\breturns_twice\b", source):
            continue
        kinds = linkage(source)
        for fn in extract.iter_functions(source, asm_rules=rules):
            calls = direct_calls(fn)
            key = unit, fn["name"]
            ir_hash = sha1(extract.canon_fn(fn).encode()).hexdigest()[:16]
            if inventory.get(quote(fn["name"], safe="$") + "@" + unit) != ir_hash:
                raise ValueError(f"SSA identity mismatch: {fn['name']}@{unit}")
            row = dict(unit=unit, name=fn["name"], ir_hash=ir_hash, linkage=kinds[fn["name"]],
                       calls=calls,
                       quiet=any(quiet_asm(i) for _, ins in fn["blocks"] for i in ins))
            if calls is not None:
                out = StringIO()
                extract.emit_lean_fn(out, fn)
                definition, marker, _ = out.getvalue().partition("\ndef asmSites_")
                if marker and "Instr.extram " not in definition:
                    row["definition"] = definition
                    row["symbol"] = extract.lean_symbol(fn["name"])
                else:
                    row["calls"] = None
            functions[key] = row
    return functions


def closure(functions, linked):
    """Bind calls, then take the greatest set closed under them."""
    public = {}
    for (unit, name), row in functions.items():
        if unit in linked and row["linkage"] == "strong":
            public.setdefault(name, []).append((unit, name))

    def resolve(unit, name):
        own = functions.get((unit, name))
        # A weak definition can be replaced at link time.
        if own and own["linkage"] != "weak":
            return unit, name
        found = public.get(name, []) if unit in linked else []
        return found[0] if len(found) == 1 else None

    targets = {key: {name: resolve(key[0], name) for name in row["calls"]}
               for key, row in functions.items() if row["calls"] is not None}
    users = {}
    for key, calls in targets.items():
        for target in calls.values():
            users.setdefault(target, []).append(key)
    dead = [key for key, calls in targets.items()
            if any(target not in targets for target in calls.values())]
    bad = set()
    while dead:
        key = dead.pop()
        if key not in bad:
            bad.add(key)
            dead.extend(users.get(key, []))
    return {key: calls for key, calls in targets.items() if key not in bad}


def reachable(root, targets):
    seen, pending = set(), [root]
    while pending:
        key = pending.pop()
        if key not in seen:
            seen.add(key)
            pending.extend(targets[key].values())
    return seen


def tree(leaves):
    """A search tree over the sorted (key, text) pairs."""
    if len(leaves) == 1:
        return f"(.leaf {leaves[0][0]} {leaves[0][1]})"
    mid = len(leaves) // 2
    return f"(.fork {leaves[mid][0]} {tree(leaves[:mid])} {tree(leaves[mid:])})"


def render(index, keys, functions, targets, templates=False):
    """One image and summary graph for the bodies named by `keys`."""
    keys = sorted(keys)
    number = {key: i for i, key in enumerate(keys)}
    code, bodies, rows = [], [], []
    for i, key in enumerate(keys):
        row = functions[key]
        space = f"Input{index}_{i}"
        implementation = int(row["ir_hash"], 16)
        imports = ", ".join(f"({json.dumps('@' + name)}, [{number[t]}])"
                            for name, t in sorted(targets[key].items()))
        sites = ", ".join(f".known 0 ⟨[{number[t]}], [], [{number[t]}]⟩"
                          for _, t in sorted(targets[key].items()))
        code.append(f"namespace {space}\n{row['definition']}\nend {space}\n")
        bodies.append((i, f"⟨{implementation}, {space}.fn_{row['symbol']}, [{imports}]⟩"))
        rows.append((i, f"⟨{implementation}, 0, 0, [.result], [{sites}], [.result]⟩"))
    theorem, claim = ((TEMPLATES, "VerifiedTemplates") if templates
                      else (THEOREM, "Verified"))
    code.append(f"def image{index} : Solver.CallGraph.ReadOnly.Image :=\n  {tree(bodies)}\n"
                f"def graph{index} : Solver.CallGraph.Graph :=\n  {tree(rows)}\n"
                f"theorem cert_{index} : Solver.CallGraph.ReadOnly.{claim} image{index} :=\n"
                f"  {theorem} (g := graph{index}) (by decide +kernel) (by decide +kernel)\n"
                f"    (by decide +kernel)\n")
    return "".join(code)


def check(code, count, guard, templates=False):
    module = "AsmReadOnly" if templates else "ReadOnly"
    header = (f"import Solver.CallGraph.{module}\nopen Klean.Llvm Solver.CallGraph\n"
              "set_option maxRecDepth 100000\n")
    fcntl.flock(guard, fcntl.LOCK_EX)
    try:
        cache.run_lean(header + code, count, cache.MEMORY_MIB, (ssa.X86_LIB,) if templates else ())
    finally:
        fcntl.flock(guard, fcntl.LOCK_UN)


def certify(work, path, functions, targets, roots, lock, size, templates):
    """Check each batch of roots and write one receipt per accepted root."""
    residual = ["binaryBinding"] if templates else []
    with lock.open("a") as guard, path.open("w") as stream:
        for batch in cache.shards(roots, size):
            trees = [reachable(root, targets) for root in batch]
            check(render(0, set().union(*trees), functions, targets, templates), 1, guard,
                  templates)
            for root, members in zip(batch, trees):
                row = functions[root]
                receipt = dict(unit=row["unit"], name=row["name"], ir_hash=row["ir_hash"],
                               residual=residual, callees=sorted(
                                   f"{functions[k]['name']}@{k[0]}:{functions[k]['ir_hash']}"
                                   for k in members - {root}))
                print(json.dumps(receipt, sort_keys=True), file=stream)
    return sha256(path.read_bytes()).hexdigest()


def replay(work, build, pack, lock, inventory, size=16):
    """Count functions with calls, so no row overlaps the call-free one.

    A tree that contains a quiet template is counted only in `templates`.
    """
    functions = collect(work, build, pack, inventory["function_hashes"])
    linked = linked_units(build)
    targets = closure(functions, linked)
    quiet = {key for key, row in functions.items() if row["quiet"]}
    # Trees without templates need no binding premise.
    plain = closure({k: dict(v, calls=None) if k in quiet else v for k, v in functions.items()},
                    linked)
    roots = sorted(key for key, calls in plain.items() if calls)
    bound = sorted(key for key, calls in targets.items()
                   if calls and reachable(key, targets) & quiet)
    receipts = certify(work, work / "read-only-callees.jsonl", functions, plain, roots, lock,
                       size, False)
    templated = certify(work, work / "read-only-callees-templates.jsonl", functions, targets,
                        bound, lock, size, True)
    total = inventory["functions_extracted"]
    return dict(property=PROPERTY, unit="emitted SSA function", theorem=THEOREM,
                machine="Solver.CallGraph.ReadOnly.machine",
                tiers=ssa.tiers(total, dict(checked=len(roots), closed=len(roots))),
                receipts_sha256=receipts,
                templates=dict(theorem=TEMPLATES, machine="implementation bound by "
                               "Solver.CallGraph.ReadOnly.templateBinding",
                               residual=["binaryBinding"],
                               tiers=ssa.tiers(total, dict(checked=len(bound), closed=0)),
                               receipts_sha256=templated))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build-dir", required=True, type=Path)
    ap.add_argument("--work-dir", required=True, type=Path,
                    help="holds the ir directory and receives the receipts")
    ap.add_argument("--inventory", required=True, type=Path, help="klean-extract --json output")
    ap.add_argument("--pack", type=Path, default=ROOT / "tests/extractor/preempt.toml")
    ap.add_argument("--lock", required=True, type=Path)
    args = ap.parse_args()
    inventory = json.loads(args.inventory.read_text())
    print(json.dumps(replay(args.work_dir.resolve(), args.build_dir.resolve(), args.pack.resolve(),
                            args.lock.resolve(), inventory), indent=2))


if __name__ == "__main__":
    main()
