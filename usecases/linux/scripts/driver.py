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
    """Bind the returned flags and both restore edges to the helper arguments."""
    walks = {}
    helpers = {fn["name"]: fn for fn in extract.iter_functions(ir)
               if fn["name"] in (rules["acquire"], rules["release"])}
    for key, ops in (("acquire", ["save", "mask", "lock"]), ("release", ["unlock", "restore"])):
        name = rules[key]
        fn = helpers[name]
        ptr = fn["pnames"][0]
        graph = dict(fn["blocks"])
        effects = {label: [] for label in graph}
        for label, block in graph.items():
            for ins in block:
                if rules[ops[0]] in ins.get("text", ins.get("raw", "")):
                    effects[label].append((ops[0], ins))
                if "site" in ins:
                    effects[label].extend((op, ins) for op in ops[1:] if ins["site"]["kind"] == rules[op])
        walk = select(fn["blocks"], effects, ops)
        selected = [(op, ins) for label in walk for op, ins in effects[label]]
        if [op for op, _ in selected] != ops:
            raise ValueError(f"unexpected lock sequence in {name}")
        walks[name] = walk
        matched = dict(selected)
        if any(not ins.get("sideeffect") for op, ins in selected if op != "unlock"):
            raise ValueError("interrupt and lock assembly must preserve side effects")
        if key == "acquire":
            save = matched["save"]
            if (save["op"] != "call_asm" or not save["result"]
                    or graph[walk[-1]][-1]["v"] != save["result"]):
                raise ValueError("helper must return the saved flags")
            expected = [ptr, str(rules["locked_value"]), ptr, str(rules["unlocked_value"])]
            if matched["lock"]["args"] != expected:
                raise ValueError("unexpected compare-exchange operands")
            continue

        _, flags = fn["pnames"]
        if not matched["unlock"]["raw"].startswith(f"{rules['unlock']}, ptr {ptr},"):
            raise ValueError("unlock must update the lock argument")
        # A set enable bit falls through the restore block. A clear bit
        # skips that block and rejoins the very same returning suffix.
        idx, = (i for i, label in enumerate(walk) if any(op == "restore" for op, _ in effects[label]))
        if not 0 < idx < len(walk) - 1:
            raise ValueError("missing conditional restore")
        branch = graph[walk[idx - 1]][-1]
        restore = graph[walk[idx]]
        join = walk[idx + 1]
        if (branch["op"] != "cbr" or successors(branch) != ["%" + join, "%" + walk[idx]]
                or len(restore) != 2 or restore[0] != matched["restore"] or restore[-1]["op"] != "br"
                or successors(restore[-1]) != ["%" + join]):
            raise ValueError("wrong restore branch or join")
        defs = {ins["result"]: ins for label in walk[:idx] for ins in graph[label] if ins.get("result")}
        cmp = defs[branch["cond"]]
        masked = defs.get(cmp.get("lhs"), {})
        bit = rules["interrupt_enable_bit"]
        if (cmp["op"] != "icmp" or cmp["pred"] != "eq" or cmp["rhs"] != "0"
                or masked.get("op") != "and" or masked["lhs"] != flags
                or not 0 <= bit < int(masked["ty"][1:]) or masked["rhs"] != str(1 << bit)):
            raise ValueError("restore must test the saved interrupt enable bit")
        walks[name + ".masked"] = walk[:idx] + walk[idx + 1:]
    return walks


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


def allocation_fields(ir, spec):
    """Resolve only the selected DWARF members. Ambiguous layouts fail closed."""
    names = [spec[k] for k in ("embedded", "storage", "handle", "bar", "descriptors",
                               "write", "publish", "consume")] + spec["read"]
    fields = {}
    for layout in extract.iter_layouts(ir):
        if layout["format"] != "dwarf":
            continue
        for member in layout.get("members", []):
            key = f"{layout.get('name')}.{member['name']}"
            if key not in names:
                continue
            offset = member["offset_bits"]
            if key in fields or offset % 8 or "DIFlagBitField" in (member["flags"] or ""):
                raise ValueError(f"ambiguous allocation field: {key}")
            fields[key] = dict(offset=offset // 8, bits=member.get("size_bits"))
    if missing := set(names) - fields.keys():
        raise ValueError(f"missing allocation fields: {missing}")
    return fields


def check_accesses(raw, blocks, debug, spec, fields, accesses):
    """Follow selected SSA operands back to one owner within this function."""
    defs = {i["result"]: i for _, block in blocks for i in block if i.get("result")}
    bindings, _, _ = debug.bindings(raw)
    owner = spec["storage"].split(".")[0]
    roots = set()

    def address(ptr):
        ins = defs.get(ptr, {})
        if ins.get("op") == "gep" and ins["elem"] == "i8" and len(ins["steps"]) == 1:
            return ins["base"], int(ins["steps"][0][1])
        return ptr, 0

    def loaded(value, ty):
        ins = defs.get(value, {})
        match = re.match(rf"load {ty}, ptr (%[\w.]+),", ins.get("raw", ""))
        if not match:
            raise ValueError(f"expected {ty} load for {value}")
        return match[1]

    def owned(ptr, key):
        base, offset = address(ptr)
        struct = debug.node(bindings.get(base)).get("name")
        expected = fields[spec[key]]["offset"]
        if struct == spec["embedded"].split(".")[0]:
            expected += fields[spec["embedded"]]["offset"]
        elif struct != owner:
            raise ValueError(f"unresolved owner for {key}")
        if offset != expected:
            raise ValueError(f"wrong allocation field for {key}")
        roots.add(base)

    seen = set()
    for op, line in accesses:
        if op == "reclaim":
            args = extract.parse_one_insn(line.strip())["args"]
            owned(loaded(args[spec["free_pointer_arg"]], "ptr"), "storage")
            bits = fields[spec["handle"]]["bits"]
            owned(loaded(args[spec["free_handle_arg"]], f"i{bits}"), "handle")
        elif op in ("ring", "notify", "mute", "reset"):
            ptr = re.search(r"elementtype\(i\d+\) (%[\w.]+)", line)[1]
            owned(loaded(address(ptr)[0], "ptr"), "bar")
        elif op in ("write", "publish", "consume", "read"):
            bits, ptr = re.search(r"\b(?:load|store) (?:volatile )?i(\d+)[^,]*, ptr (%[\w.]+),", line).groups()
            value, offset = address(ptr)
            if op == "write":
                gep = defs[value]
                if gep["op"] != "gep" or gep["elem"] != "%struct." + spec[op].split(".")[0]:
                    raise ValueError("unexpected descriptor element type")
                owned(loaded(gep["base"], "ptr"), "descriptors")
            else:
                owned(loaded(value, "ptr"), "storage")
            choices = spec[op] if op == "read" else [spec[op]]
            matches = [key for key in choices if fields[key] == dict(offset=offset, bits=int(bits))]
            if len(matches) != 1:
                raise ValueError(f"wrong field or access width for {op}")
            if op == "read":
                seen.update(matches)
    if len(roots) > 1 or (seen and seen != set(spec["read"])):
        raise ValueError("inconsistent allocation owner or incomplete index reads")


def project(ir, source, unit, pack):
    lines = source.splitlines()
    spec = pack["allocation"]
    fields = allocation_fields(ir, spec)
    debug = extract.DebugFields(ir.splitlines())
    # Line numbers in inlined headers are relative to their own DIFile.
    files = {ref for ref, name, directory in re.findall(
        r'^!(\d+) = !DIFile\(filename: "([^"]+)", directory: "([^"]*)"', ir, re.M)
        if Path(name).name == unit.name and (Path(directory) / name).resolve() == unit}
    scopes = {m[1][1:]: m[3] for line in ir.splitlines()
              if (m := extract.DEBUG_CONTEXT.match(line))}

    def in_unit(fields):
        while fields:
            if f := re.search(r"\bfile: !(\d+)", fields):
                return f[1] in files
            scope = re.search(r"\bscope: !(\d+)", fields)
            fields = scope and scopes.get(scope[1])
        return False

    locations = {}
    for ref, number, rest in re.findall(r"^!(\d+) = .*?!DILocation\(line: (\d+)(.*)$", ir, re.M):
        parent = re.search(r"inlinedAt: !(\d+)", rest)
        locations[ref] = (int(number) if in_unit(rest) else 0, parent and parent[1])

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
        accesses = {label: [] for label in effects}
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
                    bits = rule["width"] * 8
                    ptr = re.search(rf"elementtype\(i{bits}\) (%\w+)", line)[1]
                    definition, = (x.strip() for x in raw if x.strip().startswith(ptr + " = "))
                    if rule["offset"]:
                        valid = (" = getelementptr i8, ptr " in definition and
                                 f"i64 {rule['offset']}," in definition)
                    else:
                        valid = " = load ptr, ptr " in definition
                    if not valid or f"(i{bits} {rule['value']}," not in line:
                        raise ValueError(f"register mismatch: {op}")
                accesses[label].append((op, line))
                effects[label].append((op, None))
        walk = select(blocks, effects, required)
        check_accesses(raw, blocks, debug, spec, fields,
                       (item for block in walk for item in accesses[block]))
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
    return dict(foreground=fg, handler=irq, walks=walks, fields=fields)


def replay(out, runs, pack):
    device = pack["device"]
    def ops(xs):
        if not all(re.fullmatch("[a-zA-Z]+", x) for x in xs):
            raise ValueError("invalid operation")
        return "[" + ", ".join("." + x for x in xs) + "]"

    source = """import Solver.Certificate.Reclamation
import Solver.Certificate.Publication
import Solver.AxiomGate
import Solver.Certificate.Precedence
open Solver.Core Solver.Machine.Transaction
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
"""
    if not all(isinstance(device[k], bool) for k in ("release_orders", "reset_drains")):
        raise ValueError("device settings must be boolean")
    if set(runs) != {"base", "release", "reset"}:
        raise ValueError("both deletion checks are required")
    def register(op):
        rule = pack["effects"][op]
        values = [rule[k] for k in ("offset", "width", "value")]
        if not all(type(x) is int and 0 <= x < 2**64 for x in values) or not rule["width"]:
            raise ValueError("invalid MMIO register")
        return "⟨" + ", ".join(map(str, values)) + "⟩"

    if register("notify") != register("ring"):
        raise ValueError("shutdown must notify the same register")
    field = pack["allocation"]["write"]
    bits = runs["base"]["fields"][field]["bits"]
    if type(bits) is not int or bits <= 0 or bits % 8:
        raise ValueError(f"invalid descriptor field width: {field}")
    source += f"""
def descriptorBytes : Nat := {bits // 8}
def registers : Registers :=
  ⟨{register("ring")}, {register("mute")}, {register("reset")}⟩
"""
    order = pack["order"]
    source += f"""
def policy : OrderPolicy :=
  ⟨{ops(order['before_fetch'])}, {ops(order['before_consume'])}, {ops(order['before_reset'])}⟩
"""
    names = ["retired", "conditionalRetirement", "orderedCycle", "releaseRejected",
             "resetRejected", "noDrainRejected", "noDrainOrder"]
    for key, run in runs.items():
        fg, irq = run["foreground"], run["handler"]
        # Fetch, completion write, raise, delivery, reset acknowledgement and terminal state.
        depth = len(fg) + len(irq) + 6
        name = key + "Path"
        if key == "base":
            witness = f"completeCycle {name}"
        else:
            goal = {"release": "s.published && !s.visible && s.bus == .posted",
                    "reset": "s.freed && s.bus == .outstanding"}[key]
            witness = f"possible {name} (fun s => {goal}) {depth} (initial {name})"
        source += f"""
def {name} : Program :=
  ⟨{ops(fg)}, {ops(irq)}, {json.dumps(device['release_orders'])}, {json.dumps(device['reset_drains'])}⟩
theorem {name}Check : check {name} {depth} = {str(key == 'base').lower()} := by decide +kernel
theorem {name}Order : checkOrder policy {name} {depth} = {str(key == 'base').lower()} :=
  by decide +kernel
theorem {name}Witness :
    {witness} = true := by decide +kernel
"""
        names.extend([name + "Check", name + "Order", name + "Witness"])
    # A reset command with a non-draining acknowledgement must also fail.
    depth = len(runs["base"]["foreground"]) + len(runs["base"]["handler"]) + 6
    source += f"""
def noDrain : Program := {{ basePath with resetDrains := false }}
theorem noDrainOrder : checkOrder policy noDrain {depth} = true := by decide +kernel
theorem noDrainCheck : check noDrain {depth} = false := by decide +kernel
theorem noDrainWitness :
    possible noDrain (fun s => s.freed && s.bus == .outstanding)
      {depth} (initial noDrain) = true := by decide +kernel
theorem noDrainWrite (b : Binding) :
    ¬ noAccessAfterFree (execution b registers noDrain) (encode (initial noDrain)) (region b) :=
  late_write b registers noDrain noDrainWitness
"""
    names.extend(["noDrainCheck", "noDrainWitness", "noDrainWrite",
                  "projectedSafety", "orderedRead", "successfulCompletion",
                  "staleRead", "lateWrite", "sliceSafety", "physicalSafety"])
    names.extend(["fieldSafe", "fieldFetch", "fieldCompletion", "staleField",
                  "resetField", "noDrainField"])
    source += """
section
open Solver.Machine.Transaction.Publication
variable (b : Binding) (payload ram : PhysicalMemory)

theorem fieldSafe :
    noAccessAfterFree (machine b registers basePath payload) (start basePath ram) (allocation b) :=
  safe b registers basePath payload ram basePathCheck

theorem fieldFetch (width : b.descriptorWidth = descriptorBytes) {s t : World}
    (hr : Reachable (machine b registers basePath payload) (start basePath ram) s)
    (hs : (machine b registers basePath payload).step s
      (.vis (.dmaRead b.dev b.descriptorIova b.descriptor descriptorBytes)) t)
    {k : Nat} {u : World}
    (wait : Steps (Solver.Machine.Memory.semantics base .device) s (List.replicate k .tau) u)
    (i : Nat) (hi : i < descriptorBytes) :
    let addr := b.descriptor + i.toUInt64
    Solver.Machine.Memory.dmaView (P := base) (m := .device) u addr = payload addr := by
  rw [← width] at hs hi
  exact fetch b registers basePath payload ram basePathCheck hr hs wait i hi

theorem fieldCompletion :
    ∃ t, Steps (machine b registers basePath payload) (start basePath ram)
      ((throughRaise basePath ++ afterRaise basePath).map (Action.label b registers)) t ∧
      (control b t).served = true ∧ (control b t).freed = true :=
  complete b registers basePath payload ram basePathWitness

theorem staleField (width : b.descriptorWidth = descriptorBytes)
    (i : Nat) (hi : i < descriptorBytes)
    (changed : ram (b.descriptor + i.toUInt64) ≠ payload (b.descriptor + i.toUInt64)) :
    ∃ s t, Reachable (machine b registers releasePath payload) (start releasePath ram) s ∧
      (machine b registers releasePath payload).step s
        (.vis (.dmaRead b.dev b.descriptorIova b.descriptor descriptorBytes)) t ∧
      Solver.Machine.Memory.dmaView (P := base) (m := .device) t
        (b.descriptor + i.toUInt64) ≠ s.memory (b.descriptor + i.toUInt64) := by
  obtain ⟨s, t, hr, hs, _, old, new⟩ :=
    stale b registers releasePath payload ram (by decide +kernel)
  rw [← width] at hi ⊢
  exact ⟨s, t, hr, hs, by rw [old, new i hi]; exact changed⟩

theorem resetField :
    ¬ noAccessAfterFree (machine b registers resetPath payload) (start resetPath ram)
      (allocation b) :=
  late b registers resetPath payload ram (by decide +kernel)

theorem noDrainField :
    ¬ noAccessAfterFree (machine b registers noDrain payload) (start noDrain ram)
      (allocation b) :=
  late b registers noDrain payload ram (by decide +kernel)
end

theorem projectedSafety (b : Binding) :
    noAccessAfterFree (execution b registers basePath) (encode (initial basePath)) (region b) :=
  execution_safe b registers basePath basePathCheck

theorem orderedRead (b : Binding) {s t : Snapshot}
    (hr : Reachable (execution b registers basePath) (encode (initial basePath)) s)
    (hs : (execution b registers basePath).step s
      (.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)) t) :
    (decode b s).visible = true :=
  fetch_visible b registers basePath basePathCheck hr hs

theorem successfulCompletion (b : Binding) :
    ∃ x y, Steps (execution b registers basePath) (encode (initial basePath))
        ((throughRaise basePath).map (Action.label b registers)) (encode x) ∧
      x.bus = .pending ∧ x.masks ≠ 0 ∧
      Steps (execution b registers basePath) (encode x)
        ((afterRaise basePath).map (Action.label b registers)) (encode y) ∧
      y.served = true ∧ y.freed = true :=
  completeCycle_sound b registers basePath basePathWitness

theorem retired (b : Binding) :
    ContractSatisfied (execution b registers basePath) (encode (initial basePath))
      (retirement (execution b registers basePath) (encode (initial basePath)) (region b)) :=
  retirement_refined _ _ (decode b) _ _ (deps := []) basePathCheck
    (fun _ => implementation b registers basePath) ⟨device_spec b registers basePath, trivial⟩

theorem conditionalRetirement {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → State) (a : Allocation P)
    (h : AllAssumptionsHold (residual M init read basePath a)) :
    ContractSatisfied M init (retirement M init a) :=
  retirement_satisfied M init read basePath a basePathCheck h

theorem staleRead (b : Binding) :
    ∃ x t, Reachable (execution b registers releasePath) (encode (initial releasePath)) (encode x) ∧
      x.published = true ∧ x.visible = false ∧
      (execution b registers releasePath).step (encode x)
        (.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)) t :=
  stale_fetch b registers releasePath releasePathWitness

theorem lateWrite (b : Binding) :
    ¬ noAccessAfterFree (execution b registers resetPath) (encode (initial resetPath)) (region b) :=
  late_write b registers resetPath resetPathWitness

theorem orderedCycle (b : Binding) :
    ContractSatisfied (execution b registers basePath) (encode (initial basePath))
      (orderedRetirement policy b registers basePath) :=
  ordered_retirement policy b registers basePath basePathCheck basePathOrder

theorem releaseRejected (b : Binding) :
    ¬ ContractSatisfied (execution b registers releasePath) (encode (initial releasePath))
      (orderedRetirement policy b registers releasePath) :=
  missing_release policy b registers releasePath
    (ops := releasePath.foreground.takeWhile (· != .ring) ++ [.ring])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem resetRejected (b : Binding) :
    ¬ ContractSatisfied (execution b registers resetPath) (encode (initial resetPath))
      (orderedRetirement policy b registers resetPath) :=
  late_access policy b registers resetPath (lateWrite b)

theorem noDrainRejected (b : Binding) :
    ¬ ContractSatisfied (execution b registers noDrain) (encode (initial noDrain))
      (orderedRetirement policy b registers noDrain) :=
  late_access policy b registers noDrain (noDrainWrite b)

theorem sliceSafety {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → State) (a : Allocation P)
    (h : AllAssumptionsHold (residual M init read basePath a)) :
    noAccessAfterFree M init a :=
  driver_no_access_after_free M init read basePath a basePathCheck h

theorem physicalSafety {P base : Platform} {d : Solver.Machine.DeviceSpec}
    (M : MachineSemantics P) (init : MachineState P) (read : MachineState P → State)
    (a : Allocation P) (before : MachineState P → Solver.Machine.DMA.State base d)
    (r : Solver.Machine.Region)
    (h : AllAssumptionsHold (Solver.EndToEnd.requiresContract M init "allocation accounting"
      (tracking read a before r) :: residual M init read basePath a)) :
    noAccessAfterFree M init a ∧
      ∀ s, Reachable M init s → a.reclaimed s → physicalRelease (before s) r :=
  reclaim_sound M init read basePath a before r basePathCheck h

open Lean in
run_cmd do
  let env ← getEnv
  for n in [""" + ", ".join("``" + n for n in names) + """] do
    unless Klean.constantOk env n do throwError "unexpected axioms in {n}"
"""
    proof = out / "Replay.lean"
    proof.write_text(source)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", proof], cwd=ROOT, check=True)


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
    inputs = [args.pack, src / pack["source"], src / pack["locking"]["source"],
              build / ".config", build / "compile_commands.json"]

    def digests():
        return {str(p): sha256(p.read_bytes()).hexdigest() for p in inputs}

    before = digests()
    cc = json.loads((build / "compile_commands.json").read_text())

    def entry(path):
        return next(e for e in cc if Path(e["file"]) == src / path)

    lock = pack["locking"]
    path = Path(lock["source"])
    helpers = check_lock(compile_ir(entry(path), src, path, [], out / "lock.ll"), lock)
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
        run = project(ir, text, unit or src / path, pack)
        if anchor:
            expected = runs["base"]["foreground"].copy()
            expected.remove(variant)
            if (run["foreground"] != expected or run["handler"] != runs["base"]["handler"]
                    or run["fields"] != runs["base"]["fields"]):
                raise ValueError(f"unexpected projection change: {variant}")
        run["ir_sha256"] = sha256(ir.encode()).hexdigest()
        runs[variant] = run
    replay(out, runs, pack)
    if before != digests():
        raise ValueError("source, build or pack changed during replay")
    record = dict(property="driver_no_access_after_free", unit="projected transaction",
                  tiers=dict(Extracted=1, LocallyCertified=1, ConditionallyMachineVerified=1,
                             ClosedForProperty=0),
                  residual=dict(softwareContract=["projected software effects", "allocation accounting"],
                                deviceSpec=["coherent allocation, posted writes, reset acknowledgement and interrupt routing"]),
                  descriptor_field=pack["allocation"]["write"],
                  descriptor_bytes=runs["base"]["fields"][pack["allocation"]["write"]]["bits"] // 8,
                  helper_walks=helpers, inputs=before, runs=runs,
                  order=pack["order"],
                  ordered_retirement=dict(base="orderedCycle", release="releaseRejected",
                                          reset="resetRejected", no_drain="noDrainRejected"),
                  lock_ir_sha256=sha256((out / "lock.ll").read_bytes()).hexdigest(),
                  replay_sha256=sha256((out / "Replay.lean").read_bytes()).hexdigest())
    (out / "paths.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record["tiers"]))
    print("Projected replay passed. Release deletion, reset deletion and non-draining reset rejected.")


if __name__ == "__main__":
    main()
