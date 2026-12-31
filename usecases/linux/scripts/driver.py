#!/usr/bin/env python3
"""Compile one coherent DMA slice and its source deletions, then replay in Lean."""
import argparse
from collections import deque
from hashlib import sha256
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "extractor/llvm"))
import extract


def compile_ir(entry, source, path, flags, output, copy=None):
    args = shlex.split(entry["command"])
    old = Path(entry["file"]).relative_to(source)
    unit = copy or source / path
    args = [str(unit) if a == entry["file"] else
            a.replace(str(old.with_suffix("")), str(path.with_suffix("")))
             .replace(f'"{old.stem}"', f'"{path.stem}"').replace(
                 f'MODNAME={old.stem}', f'MODNAME={path.stem}')
            if a.startswith(("-DKBUILD_", "-D__KBUILD_")) else a for a in args]
    args += flags
    rc, error = extract.emit_ll(args, entry["directory"], output)
    if rc:
        raise ValueError(error)
    return output.read_text()


def body(ir, name):
    match = re.search(r"^define [^\n]*@" + re.escape(name) + r"\(.*?\n(.*?)^}",
                      ir, re.M | re.S)
    if not match:
        raise ValueError(f"missing definition: {name}")
    return match[1].splitlines()


def check_lock(ir, rules):
    def markers(name, raw):
        for line in body(ir, name):
            if raw in line:
                yield raw
            if " asm " in line:
                ins = extract.parse_one_insn(line.strip(), extract.TRIPLE.search(ir)[1])
                yield ins["site"]["kind"]

    for key, ops in (("acquire", ["save", "mask", "lock"]), ("release", ["unlock", "restore"])):
        stream = markers(rules[key], rules[ops[0]])
        for op in ops:
            if rules[op] not in stream:
                raise ValueError(f"missing {op} evidence in {rules[key]}")


def successors(term):
    match term["op"]:
        case "ret" | "unreachable":
            return []
        case "cbr":
            return [term["t"], term["f"]]
        case "br":
            return [term["target"]]
        case "switch":
            return [term["default"], *(label for _, label in term["cases"])]
        case _:
            raise ValueError(f"unhandled terminator: {term}")


def select(blocks, effects, required):
    """Shortest entry-to-return CFG walk containing the selected effects."""
    graph = {label: ins[-1] for label, ins in blocks}
    pending = deque([("entry", frozenset(), [])])
    seen = set()
    while pending:
        label, found, path = pending.popleft()
        if (label, found) in seen:
            continue
        seen.add((label, found))
        path = path + [label]
        found = found.union(op for op, _ in effects[label])
        term = graph[label]
        if term["op"] == "ret" and found.issuperset(required):
            return path
        for dest in successors(term):
            pending.append((dest.removeprefix("%"), found, path))
    raise ValueError(f"no returning path through {required}: {effects}")


def project(ir, source, pack):
    lines = source.splitlines()
    locations = {}
    for ref, number, rest in re.findall(r"^!(\d+) = .*?!DILocation\(line: (\d+)(.*)$", ir, re.M):
        parent = re.search(r"inlinedAt: !(\d+)", rest)
        locations[ref] = (int(number), parent and parent[1])

    def origins(line):
        match = re.search(r"!dbg !(\d+)", line)
        ref = match and match[1]
        while ref in locations:
            n, ref = locations[ref]
            if 0 < n <= len(lines):
                yield lines[n - 1].strip()

    lock = pack["locking"]
    walks = {}

    def expand(name, irq=False):
        required = pack["through"][name]
        if irq:
            required = pack["irq_through"].get(name, required)
        raw = body(ir, name)
        blocks = extract.parse_fn_body(raw)
        effects = {label: [] for label, _ in blocks}
        label = "entry"
        for line in raw:
            if m := extract.LABEL_RE.match(line.strip()):
                label = m[1]
            if m := re.search(r"@([\w.]+)\(", line):
                if m[1] in required + pack["expand"] + [lock["acquire"], lock["release"]]:
                    effects[label].append((m[1], extract.parse_one_insn(line.strip())))
            for op, rule in pack["effects"].items():
                if name != rule.get("function", name) or rule["ir"] not in line:
                    continue
                if "source" in rule and not any(rule["source"] in x for x in origins(line)):
                    continue
                if "offset" in rule:
                    ptr = re.search(r"elementtype\(i32\) (%\w+)", line)[1]
                    if not any(f"{ptr} = getelementptr" in x and
                               f"i64 {rule['offset']}," in x for x in raw):
                        raise ValueError("doorbell register mismatch")
                if "value" in rule and f"(i32 {rule['value']}," not in line:
                    raise ValueError("command mismatch")
                effects[label].append((op, None))
        walk = select(blocks, effects, required)
        walks[("irq." if irq else "") + name] = walk
        stack = []
        for block in walk:
            for op, ins in effects[block]:
                if op == lock["acquire"]:
                    stack.append([ins["args"][0], ins["result"]])
                    yield from ("mask", "lock")
                elif op == lock["release"]:
                    if stack.pop() != ins["args"]:
                        raise ValueError("lock pointer or saved flags mismatch")
                    yield from ("unlock", "restore")
                elif op in pack["expand"]:
                    yield from expand(op, irq)
                elif ins is None and not pack["effects"][op].get("anchor_only"):
                    yield op
        if stack:
            raise ValueError("unpaired lock")

    fg = [op for name in pack["foreground"] for op in expand(name)]
    irq = list(expand(pack["handler"], irq=True))
    return dict(foreground=fg, handler=irq, walks=walks)


def replay(out, runs, device):
    def ops(xs):
        if not all(re.fullmatch("[a-zA-Z]+", x) for x in xs):
            raise ValueError("invalid operation")
        return "[" + ", ".join("." + x for x in xs) + "]"

    source = """import Solver.Certificate.Transaction
import Solver.AxiomGate
open Solver.Core Solver.Machine.Transaction
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
"""
    if not all(isinstance(device[k], bool) for k in ("release_orders", "reset_drains")):
        raise ValueError("device settings must be boolean")
    if set(runs) != {"base", "release", "reset"}:
        raise ValueError("both deletion checks are required")
    names = []
    for key, run in runs.items():
        fg, irq = run["foreground"], run["handler"]
        # Fetch, completion write, raise, delivery, reset acknowledgement and terminal state.
        depth = len(fg) + len(irq) + 6
        name = key + "Path"
        goal = {"base": "s.served && s.freed", "release": "s.published && !s.visible",
                "reset": "s.freed && s.dmaFault"}[key]
        source += f"""
def {name} : Program :=
  ⟨{ops(fg)}, {ops(irq)}, {json.dumps(device['release_orders'])}, {json.dumps(device['reset_drains'])}⟩
theorem {name}Check : check {name} {depth} = {str(key == 'base').lower()} := by decide +kernel
theorem {name}Witness :
    possible {name} (fun s => {goal}) {depth} (initial {name}) = true := by decide +kernel
"""
        names.extend([name + "Check", name + "Witness"])
    source += """
theorem sliceSafety {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → State) (a : Allocation P)
    (h : AllAssumptionsHold (residual M init read basePath a)) :
    noAccessAfterFree M init a :=
  driver_no_access_after_free M init read basePath a basePathCheck h

open Lean in
run_cmd do
  let env ← getEnv
  for n in [""" + ", ".join("``" + n for n in [*names, "sliceSafety"]) + """] do
    unless Klean.constantOk env n do throwError "unexpected axioms in {n}"
"""
    proof = out / "Replay.lean"
    proof.write_text(source)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", proof], cwd=ROOT, check=True)
    print("driver_no_access_after_free: ConditionallyMachineVerified; release and reset deletions rejected")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source-dir", required=True, type=Path)
    ap.add_argument("--build-dir", required=True, type=Path)
    ap.add_argument("--work-dir", required=True, type=Path)
    ap.add_argument("--pack", type=Path, default=ROOT / "usecases/linux/packs/pvscsi.toml")
    args = ap.parse_args()
    src, build, out = (p.resolve() for p in (args.source_dir, args.build_dir, args.work_dir))
    if any(out.is_relative_to(p) for p in (src, build, ROOT)):
        ap.error("use a new external scratch directory")
    out.mkdir(parents=True, exist_ok=False)
    pack = tomllib.loads(args.pack.read_text())
    cc = json.loads((build / "compile_commands.json").read_text())

    def entry(path):
        return next(e for e in cc if Path(e["file"]) == src / path)

    lock = pack["locking"]
    path = Path(lock["source"])
    check_lock(compile_ir(entry(path), src, path, [], out / "lock.ll"), lock)
    path = Path(pack["source"])
    original = (src / path).read_text()
    runs = {}
    for variant, anchor in [("base", None), *pack["mutations"].items()]:
        unit, text = None, original
        flags = list(pack["extra_flags"])
        if anchor:
            if text.count(anchor) != 1:
                raise ValueError(f"ambiguous deletion: {anchor}")
            text = text.replace(anchor, anchor.removesuffix(pack["effects"][variant]["source"]))
            unit = out / variant / path.name
            unit.parent.mkdir()
            unit.write_text(text)
            flags.extend(["-iquote", str((src / path).parent)])
        ir = compile_ir(entry(pack["flags_from"]), src, path, flags, out / f"{variant}.ll", unit)
        run = project(ir, text, pack)
        if anchor:
            expected = runs["base"]["foreground"].copy()
            expected.remove(variant)
            if run["foreground"] != expected or run["handler"] != runs["base"]["handler"]:
                raise ValueError(f"unexpected projection change: {variant}")
        run["ir_sha256"] = sha256(ir.encode()).hexdigest()
        runs[variant] = run
    inputs = [args.pack, src / path, src / lock["source"], build / ".config",
              build / "compile_commands.json", out / "lock.ll"]
    record = dict(inputs={str(p): sha256(p.read_bytes()).hexdigest() for p in inputs}, runs=runs)
    (out / "paths.json").write_text(json.dumps(record, indent=2) + "\n")
    print(runs["base"])
    replay(out, runs, pack["device"])


if __name__ == "__main__":
    main()
