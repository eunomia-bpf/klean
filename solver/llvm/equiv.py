#!/usr/bin/env python3
"""Replay mixed-version call refinement and both versions' Flow contracts.

Typed block alignment by label proves Equiv for all arguments,
initial runtimes and fuel bounds. This is deliberately incomplete: changed SSA
names may remain unproved. Lean can exchange operands of symmetric
integer operations while preserving flags, widths and poison. It proves return
observations, including equal traps, under the existing call-return oracle; it
leaves UB freedom and the concrete implementation of effects open.
Only scalar integer instructions, direct calls and ordinary control flow are
supported. Each pair also needs a Flow certificate under its external pack.
A second certificate permits version changes at every instruction under a
shared scheduler and effect handler, including suspended invocations. Neutral
resource contracts also support repeated callback handoffs across versions.
The retirement certificate transfers a checked drain and an old implementation
proof to mixed traces. With --retirement-pack, replay the supplied projection
for every byte in a physical region and check handler exit across CPUs.
With vectors in that pack, also check pending interrupts and physical
DMA pins across devices at the same cut. Implementation and trace binding
remain explicit premises. Set snapshot_vectors in [equiv] to check that
the region stays stable from each selected delivery until its matching return.
An optional [equiv.quiescence] table checks controller, transfer and posted
I/O projections through the same free under an explicit trace binding.
An optional [publication] section binds exact call operands in a paired
callback to every field write, outbound barrier and repeated doorbell across branches and loops.
An optional [handoff] table checks the ordering of writes and barriers
on every returning path of each paired callback, including loops. An exact
readback pattern additionally requires a drain of the shared posted queue.
An optional [reception] section checks inbound ordering at every selected
load across mixed-version branches and loops in an interrupt handler.
An optional [cutover] table checks a normal-path acknowledgement with
drained local queues on each CPU before replacement-only dispatch.
Generated proof input is ephemeral and every certificate passes AxiomGate.
"""

import argparse
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor/llvm"))
sys.path.insert(0, str(ROOT / "solver/flow"))
import extract
import summary
import cache
import protocol
import retirement

OPS = frozenset(("add sub mul and or xor shl lshr ashr udiv sdiv urem srem "
                 "icmp select zext sext trunc phi call br cbr switch ret unreachable").split())


def io_table(fn, spec):
    """Propose block entry phases. Lean checks edge closure in both bodies."""
    cfg = summary.flow.cfg_of_fn(fn)
    outgoing = [[] for _ in fn["blocks"]]
    for src, dst in cfg["edges"]:
        outgoing[src].append(dst)
    patterns = {tuple(spec[key]): phase for key, phase in
                (("write", "pending"), ("barrier", "ready"), ("notify", "sent"), ("read", "initial"))
                if key in spec}
    # Only one structural route to a read is needed. The phase table
    # separately checks all paths, including back edges and joins.
    parent = {cfg["entry"]: None}
    witness = None
    pending = [(cfg["entry"], "initial")]
    seen = set()
    points = []
    while pending:
        block, phase = pending.pop()
        if (block, phase) in seen:
            continue
        seen.add((block, phase))
        label, body = fn["blocks"][block]
        points.append(f"({json.dumps(label)}, .{phase})")
        for ins in body:
            if ins["op"] == "call":
                tag = patterns.get((ins["callee"], *ins["args"]))
                if tag == "initial" and witness is None:
                    witness = block
                # Outbound barriers can only release a pending field.
                if tag is not None and (tag != "ready" or "read" in spec or phase == "pending"):
                    phase = tag
        for dst in outgoing[block]:
            parent.setdefault(dst, block)
            pending.append((dst, phase))
    route = []
    while witness is not None and witness != cfg["entry"]:
        route.append(fn["blocks"][witness][0])
        witness = parent[witness]
    return "[" + ", ".join(points) + "]", route[::-1]


def call_pattern(pattern, section):
    """Render the exact direct callee and every operand for Lean replay."""
    if (not isinstance(pattern, list) or not pattern or
            not all(isinstance(x, str) and x for x in pattern) or
            not re.fullmatch(extract.SYMBOL, pattern[0])):
        raise ValueError(f"invalid {section} pattern")
    args = []
    for arg in pattern[1:]:
        if not re.fullmatch(rf"[@%]{extract.SYMBOL}|0|-?[1-9][0-9]*|null", arg):
            raise ValueError(f"unsupported {section} operand {arg}")
        args.append(extract.lean_val(arg))
    return f"({json.dumps(pattern[0])}, [{', '.join(args)}])"


def pattern_for(pattern, section, fns):
    """Render a pattern at the width its call site declares.

    Emitted bodies carry each call argument at its declared type width
    (`extract.lean_arg`), and `Val.int` equality includes that width, so a
    pattern rendered at the default width never matches an `i8`/`i32` call.
    Look the pattern up in the given functions and reuse the site's widths;
    a pattern with no call site, or with sites of different widths, is a
    pack error rather than a proof that fails in Lean.
    """
    call_pattern(pattern, section)
    sites = set()
    for fn in fns:
        for _, body in fn["blocks"]:
            for ins in body:
                if (ins.get("op") == "call" and not ins.get("indirect")
                        and ins.get("callee") == pattern[0]
                        and list(ins.get("args", [])) == pattern[1:]
                        and len(ins.get("arg_tys", [])) == len(pattern) - 1):
                    sites.add(tuple(ins["arg_tys"]))
    if len(sites) == 1:
        (arg_tys,) = sites
        args = [extract.lean_arg(arg, ty) for arg, ty in zip(pattern[1:], arg_tys)]
        return f"({json.dumps(pattern[0])}, [{', '.join(args)}])"
    if len(sites) > 1:
        raise ValueError(f"{section} pattern {pattern} matches "
                         f"{len(sites)} distinct call-site widths")
    # A pattern with no site in the searched functions is not a handoff
    # proof obligation: `Handoff.effect` treats a missing readback as
    # never draining, and `handoff_table` never sees it. Keep the
    # 64-bit rendering for that case.
    return call_pattern(pattern, section)


def io_certificate(section, spec, pairs, functions, index, simulation):
    """Bind direct call operands in both typed bodies to one instruction simulation."""
    publication = section == "publication"
    keys = ("barrier", "notify") if publication else ("barrier", "read")
    required = {"pair", *keys}
    if publication:
        required.add("writes" if isinstance(spec, dict) and "writes" in spec else "write")
    if not isinstance(spec, dict) or set(spec) != required or spec["pair"] not in pairs:
        raise ValueError(f"{section} requires {', '.join(sorted(required))} with a selected pair")
    pos = pairs.index(spec["pair"])
    seen = set()

    def encode(key, pattern):
        rendered = pattern_for(pattern, section, [functions[pos][0]])
        if tuple(pattern) in seen:
            raise ValueError(f"ambiguous {section} {key} pattern")
        seen.add(tuple(pattern))
        return rendered

    rules = [f"{k} := {encode(k, spec[k])}" for k in keys]
    member = "List.mem_cons_of_mem _ <| " * pos + "List.mem_cons_self .."
    if publication:
        writes = spec["writes"] if "writes" in spec else [spec["write"]]
        if not isinstance(writes, list) or not writes:
            raise ValueError("publication requires at least one write pattern")
        patterns = [encode("write", write) for write in writes]
        rules.append(f"writes := [{', '.join(patterns)}]")
        # Operand ordering preserves call arguments and control flow.
        tables = ", ".join(io_table(functions[pos][0], dict(spec, write=w))[0] for w in writes)
        goal = "Publication.DescriptorRefinement"
        proof = f"Publication.descriptor_refinement (tables := [{tables}]) cert_{simulation} ({member})"
    else:
        goal = "Reception.Refinement"
        table, route = io_table(functions[pos][0], spec)
        proof = (f"Reception.refinement (table := {table}) (route := {json.dumps(route)}) "
                 f"cert_{simulation} ({member})")
    return (f"theorem cert_{index} : {goal} (view := stmtView) pairedBodies "
            f"(Before{pos}.fn_body, After{pos}.fn_body) {{ {', '.join(rules)} }} :=\n"
            f"  {proof} (by decide +kernel)\n")


def quiescence_certificate(spec, index, simulation):
    """Encode the projections as data. Lean checks all ordering and drain conditions."""
    keys = {"vector", "device", "register", "interrupts", "transfers", "posted"}
    if not isinstance(spec, dict) or set(spec) != keys:
        raise ValueError("quiescence requires " + ", ".join(sorted(keys)))

    def natural(value):
        if type(value) is not int or value < 0:
            raise ValueError("quiescence identifiers must be nonnegative integers")
        return value

    def actions(key, tags):
        xs = spec[key]
        if not isinstance(xs, list) or any(x not in tags for x in xs):
            raise ValueError(f"invalid quiescence {key} projection")
        return "[" + ", ".join("." + x for x in xs) + "]"

    irq = []
    if not isinstance(spec["interrupts"], list):
        raise ValueError("expected a list of interrupt events")
    for event in spec["interrupts"]:
        if (not isinstance(event, list) or len(event) != 2 or
                event[0] not in ("raise", "deliver", "resume")):
            raise ValueError("expected [raise, source], [deliver, cpu] or [resume, cpu]")
        irq.append(f".{event[0]} {natural(event[1])}")
    transfers = actions("transfers", ("submit", "complete"))
    posted = actions("posted", ("write", "readback"))
    return (f"def shutdown : Klean.Lifecycle.QuiescenceScript := {{\n"
            f"  vector := {natural(spec['vector'])}, device := {natural(spec['device'])}, "
            f"register := {natural(spec['register'])},\n"
            f"  interrupts := [{', '.join(irq)}], transfers := {transfers}, posted := {posted} }}\n"
            f"theorem cert_{index} : ProjectedQuiescence (view := stmtView) pairedBodies shutdown :=\n"
            f"  projected_quiescence cert_{simulation} (by decide +kernel)\n")


def cutover_certificate(spec, index, simulation):
    """Replay each CPU's first acknowledgement in one ordered projection."""
    if not isinstance(spec, dict) or set(spec) != {"profile", "cpus", "ack", "events"}:
        raise ValueError("cutover requires profile, cpus, ack and events")
    cpus, name, profile = spec["cpus"], spec["ack"], spec["profile"]
    if (not isinstance(cpus, list) or not cpus or
            any(type(c) is not int or c < 0 for c in cpus) or len(set(cpus)) != len(cpus)):
        raise ValueError("expected distinct nonnegative cutover CPUs")
    if not isinstance(name, str) or not re.fullmatch(extract.SYMBOL, name):
        raise ValueError("expected a cutover acknowledgement symbol")
    if profile not in ("device", "x86Tso", "sc", "sequential"):
        raise ValueError("invalid cutover profile")
    if profile == "sequential" and len(cpus) != 1:
        raise ValueError("sequential cutover requires one CPU")
    single = cpus[0] if profile == "sequential" else None
    memory = f"(.sequential {single})" if single is not None else f".{profile}"
    if not isinstance(spec["events"], list):
        raise ValueError("expected a list of cutover events")
    events = []
    for row in spec["events"]:
        if isinstance(row, list) and row and row[0] == "ack":
            _, cpu = row
            if retirement.natural(cpu) not in cpus:
                raise ValueError("acknowledgement from an unlisted CPU")
            events.append(f".vis (.externalReturn {cpu} {json.dumps(name)})")
        else:
            events.append(retirement.label(row, single))
    return (f"def cutoverTrace : Solver.Core.Trace := [{', '.join(events)}]\n"
            f"theorem cert_{index} : Cutover.Refinement (view := stmtView) pairedBodies {memory} "
            f"{json.dumps(name)} {cpus} cutoverTrace :=\n"
            f"  Cutover.refinement cert_{simulation} (by decide +kernel)\n")


def scalar(ty):
    return isinstance(ty, str) and re.fullmatch(r"i[1-9][0-9]*", ty) is not None


def definition(fn, name):
    if not fn["blocks"] or fn["blocks"][0][0] != "entry":
        raise ValueError(f"{fn['name']}: evaluator requires the first block to be entry")
    if not scalar(fn["ret"]) or not all(map(scalar, fn["ptypes"])):
        raise ValueError("only integer function signatures are supported")
    for _, block in fn["blocks"]:
        for ins in block:
            if ins["op"] not in OPS or "site" in ins or ins.get("indirect"):
                raise ValueError(f"unsupported relational instruction: {ins['op']}")
            for key in ("ty", "from", "to"):
                if key in ins and not scalar(ins[key]):
                    raise ValueError(f"unsupported relational type: {ins[key]}")
    out = io.StringIO()
    extract.emit_lean_fn(out, dict(fn, name=name))
    body = out.getvalue().partition("\ndef asmSites_")[0] + "\n"
    if extract.UNSUPPORTED in body:
        raise ValueError(f"{fn['name']}: unsupported relational operand")
    return body


def posted_prefix(functions, teardown, patterns):
    """Project exact direct calls up to the protocol's checked free site."""
    if not isinstance(patterns, dict) or patterns.keys() != {"write", "readback"}:
        raise ValueError("posted_io requires write and readback call patterns")
    effects = {}
    for kind, pattern in patterns.items():
        if (not isinstance(pattern, list) or not pattern or
                not all(isinstance(s, str) and s for s in pattern)):
            raise ValueError("expected [symbol, argument, ...] for posted_io")
        effects[tuple(pattern)] = kind
    symbols = {key[0] for key in effects}
    free = teardown["free"][0]
    if len(effects) != 2 or free in symbols:
        raise ValueError("ambiguous posted_io patterns")
    # protocol.obligations validates the straight-line control flow, direct
    # calls and exact release operands. A later read cannot justify this free.
    trace = []
    for ins in functions[teardown["function"]]["blocks"][0][1]:
        if ins["op"] != "call":
            continue
        name = ins["callee"]
        if name == free:
            return trace
        if name in symbols:
            key = (name, *ins["args"])
            if key not in effects:
                raise ValueError(f"unmatched posted_io arguments for {name}")
            trace.append(effects[key])
    raise ValueError("missing release in posted_io teardown")


def posted_certificate(traces, count, size, pack_end):
    code = []
    scripts = []
    for i, trace in enumerate(traces):
        script = "[" + ", ".join("." + event for event in trace) + "]"
        scripts.append(script)
        code.append(f"theorem cert_{count+i} : Solver.Machine.Memory.Posted.check "
                    f"{script} = true := by decide +kernel\n")
    # Resolve the simulation by its Lean type among the pack theorems.
    # Adding another relational property must not shift the proof reference.
    bodies = "[" + ", ".join(f"(Before{i}.fn_body, After{i}.fn_body)" for i in range(size)) + "]"
    proofs = ", ".join(f"cert_{i}" for i in range(4 * size, pack_end))
    left, right = scripts
    code.append(f"theorem cert_{count+2} : PostedRefinement (view := stmtView) {bodies} {left} {right} :=\n"
                f"  posted_refinement (by solve_by_elim only [{proofs}]) cert_{count} cert_{count+1}\n")
    return "".join(code)


def certificate(pairs, functions, rules, contracts=None):
    pieces = ["import Solver.Llvm.Equiv\n", cache.SCAN_HEADER,
              "open Klean.Llvm\n"]
    verdicts = []
    bodies = []
    for i, ((old_name, new_name), (a, b)) in enumerate(zip(pairs, functions, strict=True)):
        # Keep both independent extracted definitions; only their display names
        # are changed. Register names, flags, operands and block labels survive.
        left_body, right_body = definition(a, "body"), definition(b, "body")
        pieces.extend([f"namespace Before{i}\n", left_body, f"end Before{i}\n",
                       f"namespace After{i}\n", right_body, f"end After{i}\n"])
        reordered = [label for label, _ in a["blocks"]] != [label for label, _ in b["blocks"]]
        # Select a proof strategy only. Both original definitions reach Lean.
        changed = (sorted(extract.emit_block(block, a) for block in a["blocks"]) !=
                   sorted(extract.emit_block(block, b) for block in b["blocks"])
                   if reordered else left_body != right_body)
        left, right = f"Before{i}.fn_body", f"After{i}.fn_body"
        if changed:
            left, right = f"(orderedFn {left})", f"(orderedFn {right})"
        proof = ("sameCode_of_table rfl rfl (by rfl)" if reordered else
                 "by exact ⟨rfl, rfl, fun _ => rfl⟩")
        pieces.append(f"theorem cert_{4*i} : SameCode {left} {right} :=\n  {proof}\n")
        bodies.append(f"(Before{i}.fn_body, After{i}.fn_body)")
        boundaries = []
        checks = []
        assumptions = set()
        for side, fn in enumerate((a, b), 1):
            selectors = set()
            projection = summary.project(fn, rules, selectors)
            if contracts and fn["name"] in contracts["callbacks"]:
                for key in sorted(selectors):
                    if summary.lookup(key, rules) != summary.lookup(key, contracts["rules"]):
                        raise ValueError(f"{fn['name']}: inconsistent Flow contract for {key[1]}")
            assumptions.update(name for kind, name in selectors if kind == "calls")
            # Explicit empty boundaries prevent inferred entry/exit assumptions
            # when the pair has no named function contract.
            if projection[1] is None:
                projection = (projection[0], [[], []])
            status, proof = summary.obligation(fn, projection)
            if status != "candidate":
                raise ValueError(f"{fn['name']}: Flow {status}")
            boundaries.append(proof[2:])
            index = 4*i + side
            pieces.append(summary.render_scan(index, proof))
            checks.append(f"(EnvSpec.Flow.check_sound cert_{index}).1"
                          if summary.has_guards(proof[0]) else f"cert_{index}")
        if boundaries[0] != boundaries[1]:
            raise ValueError("Flow boundary mismatch between paired functions")
        left, right = (json.dumps(boundary) for boundary in boundaries)
        repeatable = boundaries[0][0] == boundaries[0][1]
        if repeatable:
            held = json.dumps(boundaries[0][0])
            pieces.append(f"theorem cert_{4*i+3} : Repeatable cfg_f{4*i+1} cfg_f{4*i+2} {held} :=\n"
                          f"  mixed_returns {checks[0]} {checks[1]}\n")
        else:
            pieces.append(f"theorem cert_{4*i+3} :\n"
                          f"    ({left} : List (List String)) = {right} := by rfl\n")
        verdicts.append(dict(old=old_name, new=new_name, repeatable=repeatable, reordered=reordered,
                             alignment="commutative" if changed else "exact",
                             external_calls=sorted(assumptions),
                             unprojected_calls=sorted(n for n in assumptions if ("calls", n) not in rules)))
    # One simulation covers arbitrary dispatch across the entire pack.
    changed = any(v["alignment"] == "commutative" for v in verdicts)
    base = 4 * len(pairs)
    if changed:
        relation, simulation = "Ordered", "ordered_refinement"
        aligned = "".join(f"ordered_cons cert_{4*i}"
                          + (".ordered" if v["alignment"] == "exact" else "") + " <| "
                          for i, v in enumerate(verdicts)) + "(by simp [Ordered])"
        equivalent = f"ordered_equiv (cert_{base} p hp)"
    else:
        relation, simulation = "Aligned", "aligned_refinement"
        aligned = "".join(f"aligned_cons cert_{4*i} <| " for i in range(len(pairs))) + "aligned_nil"
        equivalent = f"(cert_{base} p hp).equiv"
    view = "orderedStmt" if changed else "id"
    pieces.append(f"abbrev stmtView : Stmt → Stmt := {view}\n")
    pieces.append(f"def pairedBodies : List (Fn × Fn) := [{', '.join(bodies)}]\n")
    pieces.append(f"theorem cert_{base} : {relation} pairedBodies :=\n  {aligned}\n")
    pieces.append(f"theorem cert_{base+1} : ContextualRefinement pairedBodies :=\n"
                  f"  contextual_refinement (fun p hp => {equivalent})\n")
    pieces.append(f"theorem cert_{base+2} : StepRefinement stmtView pairedBodies :=\n"
                  f"  {simulation} cert_{base}\n")
    pieces.append(f"theorem cert_{base+3} : RetirementRefinement (view := stmtView) pairedBodies :=\n"
                  f"  retirement_refinement cert_{base+2}\n")
    pieces.append(f"theorem cert_{base+4} : QuiescenceRefinement (view := stmtView) pairedBodies :=\n"
                  f"  quiescence_refinement cert_{base+2}\n")
    pieces.append(f"theorem cert_{base+5} : ModuleRefinement stmtView pairedBodies :=\n"
                  f"  module_refinement cert_{base+2}\n")
    return "".join(pieces), verdicts, base + 6, base + 2


def handoff_table(fn, profile, fences, readback, channel):
    """Propose reachable queue states. Lean checks both bodies by label."""
    blocks = fn["blocks"]
    cfg = summary.flow.cfg_of_fn(fn)
    outgoing = [[] for _ in blocks]
    for src, dst in cfg["edges"]:
        outgoing[src].append(dst)
    drains = {"dmaWmb"}
    if profile != "device":
        drains.update(("mfence", "seqCst", "smpMb", "hwFence"))
    pending = [(cfg["entry"], True)]
    seen = set()
    points = []
    returning = False
    while pending:
        block, dirty = pending.pop()
        if (block, dirty) in seen:
            continue
        seen.add((block, dirty))
        label, body = blocks[block]
        points.append(f"({json.dumps(label)}, {json.dumps(dirty)})")
        for ins in body:
            if ins["op"] == "ret":
                returning = True
            if ins["op"] != "call":
                continue
            if [ins["callee"], *ins["args"]] == readback:
                if channel == "posted":
                    dirty = False
                continue
            tag = fences.get(ins["callee"])
            if tag is None:
                dirty = True
            elif ins["args"]:
                raise ValueError(f"{fn['name']}: handoff fence requires zero arguments")
            elif channel == "cpu" and tag in drains:
                dirty = False
        pending.extend((dst, dirty) for dst in outgoing[block])
    if not returning:
        raise ValueError(f"{fn['name']}: no reachable handoff return")
    return "[" + ", ".join(points) + "]"


def handoff_certificate(spec, pairs, before, index):
    if not isinstance(spec, dict) or set(spec) - {"profile", "cpu", "fences", "readback"}:
        raise ValueError("invalid handoff table")
    profile, fences = spec.get("profile"), spec.get("fences")
    if profile not in ("device", "x86Tso", "sc", "sequential"):
        raise ValueError("invalid handoff profile")
    selected = "." + profile
    if profile == "sequential":
        cpu = spec.get("cpu")
        if type(cpu) is not int or cpu < 0:
            raise ValueError("sequential handoff requires a CPU number")
        selected += f" {cpu}"
    elif "cpu" in spec:
        raise ValueError("only sequential handoff selects a CPU")
    tags = {"compilerBarrier", "acquire", "release", "acqRel", "seqCst",
            "smpMb", "hwFence", "mfence", "dmaWmb", "dmaRmb"}
    if not isinstance(fences, dict) or not fences or any(
            not re.fullmatch(extract.SYMBOL, sym) or not isinstance(tag, str) or tag not in tags
            for sym, tag in fences.items()):
        raise ValueError("expected direct handoff fence symbols with valid orders")
    rules = ", ".join(f"({json.dumps(sym)}, .{tag})" for sym, tag in sorted(fences.items()))
    readback = spec.get("readback")
    pattern = "none"
    if "readback" in spec:
        pattern = "some " + pattern_for(readback, "handoff readback", before.values())
        if readback[0] in fences:
            raise ValueError("handoff readback cannot also be a fence")

    def checked(channel, number):
        chain = []
        for left, _ in pairs:
            table = handoff_table(before[left], profile, fences, readback, channel)
            chain.append(f"Handoff.checked_cons (table := {table}) (by decide +kernel) <| ")
        return (f"theorem cert_{number} : Handoff.Checked policy .{channel} pairedBodies :=\n"
                f"  {''.join(chain)}(by simp [Handoff.Checked])\n")

    proofs = ", ".join(f"cert_{i}" for i in range(4 * len(pairs), index))
    code = (f"def policy : Handoff.Policy := {{ profile := {selected}, fences := [{rules}], "
            f"readback := {pattern} }}\n" + checked("cpu", index) +
            f"theorem cert_{index+1} : Handoff.Returns (view := stmtView) policy pairedBodies :=\n"
            f"  Handoff.returns cert_{index} (by solve_by_elim only [{proofs}])\n"
            f"theorem cert_{index+2} : Handoff.Retires (view := stmtView) policy pairedBodies :=\n"
            f"  Handoff.retires cert_{index} (by solve_by_elim only [{proofs}])\n")
    if readback is None:
        return code, 3
    code += checked("posted", index+3)
    code += (f"theorem cert_{index+4} : Handoff.PostedReturns (view := stmtView) policy pairedBodies :=\n"
             f"  Handoff.posted_returns cert_{index} cert_{index+3} (by solve_by_elim only [{proofs}])\n")
    return code, 5


def snapshot_certificate(selected, region, simulation, retirement_index, index):
    """Reuse the exact projected trace and reclamation proof from this replay."""
    if "vectors" not in region:
        raise ValueError("snapshot_vectors requires vectors in the retirement pack")
    if not isinstance(selected, list) or not selected:
        raise ValueError("snapshot_vectors must be a nonempty list")
    selected = [retirement.natural(v) for v in selected]
    if len(set(selected)) != len(selected):
        raise ValueError("duplicate snapshot vector")
    profile = "." + region["profile"]
    if "cpu" in region:
        profile = f"({profile} {region['cpu']})"
    return (f"theorem cert_{index} : SnapshotRefinement (view := stmtView) pairedBodies {profile} "
            f"⟨{region['base']}, {region['size']}⟩ {region['vectors']} {selected} retirementPrefix :=\n"
            f"  snapshot_refinement cert_{simulation} cert_{retirement_index} "
            "(by decide +kernel) (by decide +kernel) (by decide +kernel)\n")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("old", type=Path)
    ap.add_argument("new", type=Path)
    ap.add_argument("--fn", help="same symbol in both worlds")
    ap.add_argument("--pack", type=Path, required=True,
                    help="TOML with [equiv].pairs and flow_pack (relative to this file)")
    ap.add_argument("--retirement-pack", type=Path,
                    help="TOML memory profile, physical region and projected trace through free")
    ap.add_argument("--json", type=Path)
    args = ap.parse_args(argv)
    try:
        spec = tomllib.loads(args.pack.read_text())
        cutover = spec.pop("cutover", None)
        handoff = spec.pop("handoff", None)
        io_specs = {key: spec.pop(key) for key in ("publication", "reception") if key in spec}
        config = spec.get("equiv")
        if (set(spec) != {"equiv"} or not isinstance(config, dict) or
                set(config) - {"pairs", "flow_pack", "protocol_pack", "posted_io", "quiescence",
                               "snapshot_vectors"} or
                not isinstance(config.get("flow_pack"), str) or not config["flow_pack"]):
            raise ValueError("expected [equiv] with pairs and a flow_pack path")
        if "snapshot_vectors" in config and not args.retirement_pack:
            raise ValueError("snapshot_vectors requires --retirement-pack")
        pairs = [[args.fn, args.fn]] if args.fn else config.get("pairs")
        if not isinstance(pairs, list) or not pairs or any(
                not isinstance(p, list) or len(p) != 2 or
                any(not isinstance(n, str) or not n for n in p) for p in pairs):
            raise ValueError("expected nonempty pairs of function names")
        if len({tuple(p) for p in pairs}) != len(pairs):
            raise ValueError("duplicate relational pair")
        rules = summary.load_pack(args.pack.parent / config["flow_pack"])
        names, contracts = set(), None
        if "posted_io" in config and "protocol_pack" not in config:
            raise ValueError("posted_io requires a protocol_pack with a teardown")
        if "protocol_pack" in config:
            if not isinstance(config["protocol_pack"], str):
                raise ValueError("expected a protocol pack path")
            names, contracts = protocol.load(args.pack.parent / config["protocol_pack"])
        before = protocol.select(args.old, names | {p[0] for p in pairs})
        after = protocol.select(args.new, names | {p[1] for p in pairs})
        functions = [(before[a], after[b]) for a, b in pairs]
        code, verdicts, count, simulation = certificate(pairs, functions, rules, contracts)
        if handoff is not None:
            extra, added = handoff_certificate(handoff, pairs, before, count)
            code += extra
            count += added
        worlds = {}
        for section, patterns in io_specs.items():
            code += io_certificate(section, patterns, pairs, functions, count, simulation)
            count += 1
        if contracts:
            code = "import Solver.Lifecycle.Machine\n" + protocol.IMPORTS + code
            pack_end = count
            drains = {}
            for side, functions in (("old", before), ("new", after)):
                extra, worlds[side] = protocol.obligations(functions, contracts, count)
                # protocol.obligations emits the per-source drain proofs first.
                drains[side] = {source: (index, "[" + ", ".join("." + e for e in trace) + "]")
                                for index, (source, trace) in enumerate(worlds[side]["readers"].items(), count)}
                count += worlds[side]["certificates"]
                code += extra
            if "posted_io" in config:
                posted = {side: posted_prefix(fns, contracts["teardown"], config["posted_io"])
                          for side, fns in (("old", before), ("new", after))}
                code += posted_certificate(posted.values(), count, len(pairs), pack_end)
                count += 3
            for source, (i, left) in drains["old"].items():
                j, right = drains["new"][source]
                code += (f"theorem cert_{count} : Klean.Lifecycle.Drain.MixedSafe {left} {right} :=\n"
                         f"  Klean.Lifecycle.Drain.mixed_safe cert_{i} cert_{j}\n")
                code += (f"theorem cert_{count+1} : DrainRefinement (view := stmtView) pairedBodies {left} {right} :=\n"
                         f"  drain_refinement cert_{simulation} cert_{count}\n")
                count += 2
        if args.retirement_pack:
            retirement_index = count
            extra, region, count = retirement.certificate(args.retirement_pack, simulation, count)
            code += extra
            if "snapshot_vectors" in config:
                code += snapshot_certificate(config["snapshot_vectors"], region, simulation,
                                             retirement_index, count)
                region["snapshot_vectors"] = config["snapshot_vectors"]
                region["snapshot_property"] = "stable-from-delivery-until-matching-return"
                count += 1
        if "quiescence" in config:
            code += quiescence_certificate(config["quiescence"], count, simulation)
            count += 1
        if cutover is not None:
            code += cutover_certificate(cutover, count, simulation)
            count += 1
        cache.run_lean(code, count, cache.MEMORY_MIB)
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as err:
        print(f"equivalence unproved: {err}", file=sys.stderr)
        if args.json:
            args.json.write_text(json.dumps(dict(status="unproved", method="structural")) + "\n")
        return 1
    changed = any(v["alignment"] == "commutative" for v in verdicts)
    report = dict(status="proved", method="commutative" if changed else "structural",
                  pairs=verdicts, module_contract="conditional-on-old-contract-and-lifecycle",
                  module_observation="ordered-symmetric-operands" if changed else "exact",
                  flow_certificates=2 * len(verdicts), flow_relation="equal-entry-exit",
                  observation="return-or-trap", transition="mixed-version-call-boundary",
                  interleaving="per-instruction-shared-context",
                  retirement="conditional-on-old-implementation-and-trace",
                  quiescence="conditional-per-vector-and-device",
                  coverage=dict(Extracted=len(verdicts), LocallyCertified=len(verdicts),
                                ConditionallyMachineVerified=0, ClosedForProperty=0),
                  obligations=["external contracts", "scheduler and instruction effect binding",
                               "dispatch and binary binding", "old lifecycle projection and access coverage",
                               "interrupt and memory frames", "initial queues and checked drain trace",
                               "initially quiet vector and idle device", "controller and DMA transfer projection"])
    report["obligations"].append("old machine contract for the same initial state")
    if changed:
        report["obligations"].append("effect handler observes symmetric operands in canonical order")
    if args.retirement_pack:
        report["region_retirement"] = region
        report["obligations"].extend(["initially empty handler stacks and region queues",
                                      "projected prefix binding through free and controller steps",
                                      "physical range bound to the same allocation generation"])
        if "readbacks" in region:
            region["posted_queues"] = "drained-before-selected-deliveries-and-at-free"
            report["obligations"].extend(["all MMIO reads, writes and port outputs through free",
                                          "device specifications and addressed queue drain frames"])
        if "snapshot_vectors" in region:
            report["obligations"].append("device contract and matching handler loads in the same execution")
        if "vectors" in region:
            report["obligations"].extend(["initially clear selected vectors and empty DMA ledger",
                                          "all raises, submissions and completions in the same prefix",
                                          "pinned transfer projection and coherent completion semantics"])
    if "quiescence" in config:
        report["quiescence_script"] = config["quiescence"]
        report["obligations"].extend(["same execution prefix through free for all three projections",
                                      "posted queue frame and readback register binding"])
    if worlds:
        if "posted_io" in config:
            report["posted_io"] = posted
            report["obligations"].extend(["device readback semantics and queue projection",
                                          "interleaved I/O binding through free"])
        report["protocol"] = worlds
        report["mixed_reader_sources"] = sorted(drains["old"])
        report["reader_refinement"] = "conditional-on-old-shared-gate"
        report["obligations"].append("shared registration and synchronous drain")
    if cutover is not None:
        report["cutover"] = dict(cutover, property="conditional-replacement-only-suffix")
        report["obligations"].extend(["one cutover trace with initially empty service stacks",
                                      "all dispatch CPUs covered and acknowledgements persistent",
                                      "normal-path acknowledgement implementation and queue projection"])
        if cutover["profile"] != "device":
            report["obligations"].append("inactive device queues clear at cutover trace entry")
    report.update(io_specs)
    if "reception" in io_specs:
        report["reception_paths"] = "mixed-block-prefixes-and-returns"
        report["obligations"].extend(["coherent device completion and unique pinned transaction",
                                      "fresh source, unique pending route at delivery and completion-to-request binding",
                                      "balanced handler and exact inbound barrier and load binding",
                                      "drained byte, no competing CPU or pinned DMA write"])
    if "publication" in io_specs:
        publication = io_specs["publication"]
        report["publication_fields"] = len(publication["writes"]) if "writes" in publication else 1
        report["publication_paths"] = "mixed-block-prefixes-and-returns"
        report["obligations"].extend(["call lowering and physical descriptor and register binding",
                                      "one physical trace for every field through the same doorbell",
                                      "projected effects at the issuing invocation's interrupt depth",
                                      "device frame and unchanged descriptor until DMA read"])
    if handoff is not None:
        report["handoff"] = dict(handoff, property="drained-on-every-return",
                                 dispatch="per-block-including-nested-handlers")
        report["obligations"].extend(["fence implementations and per-CPU trace projection",
                                      "matched delivery, balanced nested callbacks and return"])
        if "readback" in handoff:
            report["handoff"]["posted"] = "drained-on-every-return"
            report["obligations"].extend(["device and register readback contract",
                                          "same handler path and all CPUs' posted I/O through return"])
        if handoff["profile"] != "device":
            report["obligations"].append("inactive device queues start clear")
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
