"""Replay projected reader lifetimes and bounded callback Flow certificates."""

import argparse
import graphlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

import cache
import summary
import extract
import buffer
import initialize


def teardown(fn, free, readers):
    """Project a straight-line release routine independently for each source."""
    if (len(fn["blocks"]) != 1 or not fn["blocks"][0][1]
            or fn["blocks"][0][1][-1]["op"] != "ret"):
        raise ValueError("expected a straight-line teardown returning normally")
    effects = {}
    traces = {}

    def bind(pattern, events, source):
        if (not isinstance(pattern, list) or not pattern or
                not all(isinstance(s, str) and s for s in pattern)):
            raise ValueError("expected [symbol, argument, ...]")
        key = tuple(pattern)
        if key in effects:
            raise ValueError(f"ambiguous event {pattern}")
        effects[key] = source, events

    bind(free, ["free"], None)
    for source, rule in readers.items():
        if not source or not isinstance(rule, dict) or set(rule) not in ({"close", "drain"}, {"sync"}):
            raise ValueError("expected a synchronous removal or a close/drain pair")
        traces[source] = []
        for event, pattern in rule.items():
            bind(pattern, ["close", "drain"] if event == "sync" else [event], source)
    if not traces:
        raise ValueError("expected at least one reader source")
    symbols = {key[0] for key in effects}
    loads = {}
    for ins in fn["blocks"][0][1][:-1]:
        if ins["op"] == "load":
            match = re.fullmatch(rf"load [^,]+, ptr (@{extract.SYMBOL})(?:, align [0-9]+)?",
                                 ins["raw"])
            if match:
                loads[ins["result"]] = "*" + match[1]
        elif ins["op"] == "call" and not ins["indirect"]:
            if ins["callee"] not in symbols:
                continue
            key = (ins["callee"], *(loads.get(arg, arg) for arg in ins["args"]))
            if key not in effects:
                raise ValueError(f"unmatched event arguments for {key[0]}")
            source, events = effects[key]
            for name, trace in traces.items():
                if source is None or name == source:
                    trace.extend(events)
        else:
            raise ValueError(f"unsupported teardown operation {ins['op']}")
    return traces


def ranks(cfg):
    rank = [0] * cfg["n"]
    outgoing = [[] for _ in rank]
    for a, b in cfg["edges"]:
        outgoing[a].append(b)
    for i in graphlib.TopologicalSorter(dict(enumerate(outgoing))).static_order():
        rank[i] = max((rank[b] + 1 for b in outgoing[i]), default=0)
    return rank


IMPORTS = "import Solver.Lifecycle.Drain\nimport Solver.Llvm.Summary\nimport Solver.Llvm.Buffer\n"


def select(path, names):
    found = {}
    for fn in extract.iter_functions(path.read_text()):
        if fn["name"] in names:
            if fn["name"] in found:
                raise ValueError(f"duplicate function {fn['name']}")
            found[fn["name"]] = fn
    missing = names - found.keys()
    if missing:
        raise ValueError(f"missing functions: {sorted(missing)}")
    return found


def load(pack):
    spec = tomllib.loads(pack.read_text())
    if set(spec) - {"teardown", "readers", "flow_pack", "callbacks", "templates", "buffers", "setup"}:
        raise ValueError("unknown protocol section")
    for section, value in spec.items():
        if section != "flow_pack" and not isinstance(value, dict):
            raise ValueError(f"expected a table for {section}")
    end = spec["teardown"]
    if set(end) != {"function", "free"}:
        raise ValueError("expected teardown function and free event")
    callbacks = spec.get("callbacks", {})
    wanted = {end["function"], *callbacks}
    rules = summary.load_pack(pack.parent / spec["flow_pack"]) if callbacks else {}
    templates = {}
    for kind, pattern in spec.get("templates", {}).items():
        if not isinstance(pattern, list) or not pattern or tuple(pattern) in templates:
            raise ValueError("expected distinct assembly templates and operands")
        templates[tuple(pattern)] = kind
    buffers = spec.get("buffers", {})
    if buffers.keys() - callbacks.keys() or any(not isinstance(v, dict) for v in buffers.values()):
        raise ValueError("expected buffer contracts on selected callbacks")
    setup = spec.get("setup")
    if setup is not None:
        if set(setup) != {"function", "acquire"} or end["function"] not in callbacks:
            raise ValueError("expected setup function, acquisitions and checked teardown")
        wanted.add(setup["function"])
    spec.update(callbacks=callbacks, templates=templates, rules=rules, buffers=buffers)
    return wanted, spec


def obligations(functions, config, offset=0):
    end = config["teardown"]
    callbacks = config["callbacks"]
    rules = config["rules"]
    setup = config.get("setup")
    traces = teardown(functions[end["function"]], end["free"], config["readers"])
    parts = []
    for i, trace in enumerate(traces.values(), offset):
        events = ", ".join("." + e for e in trace)
        parts.append(f"theorem cert_{i} : Klean.Lifecycle.Drain.check [{events}] = true := by decide +kernel\n")
    bounds = {}
    actions = {}
    for j, (name, required) in enumerate(callbacks.items()):
        fn = functions[name]
        for _, block in fn["blocks"]:
            for ins in block:
                if ins["op"] == "call_asm":
                    kind = config["templates"].get((ins["text"], *ins["args"]))
                    if kind:
                        ins["site"]["kind"] = kind
                if ins.get("indirect") or ins["op"] in ("unreachable", "callbr"):
                    raise ValueError(f"{name}: unsupported control transfer")
        projection = summary.project(fn, rules, set())
        status, proof = summary.obligation(fn, projection)
        if status != "candidate":
            raise ValueError(f"{name}: Flow {status}")
        cfg = proof[0]
        actions[name] = [a for b, a in cfg["actions"] if proof[1][b] is not None and a != "ret"]
        if not isinstance(required, list) or not set(required) <= set(actions[name]):
            raise ValueError(f"{name}: missing required effects")
        rank = ranks(cfg)
        bounds[name] = rank[cfg["entry"]] + 1
        i = offset + len(traces) + 2 * j
        parts.append(summary.render_scan(i, proof))
        parts.append(f"def rank_{i} (b : Nat) : Nat := (#[{', '.join(map(str, rank))}] : "
                     f"Array Nat)[b]?.getD 0\n"
                     f"theorem cert_{i+1} : checkRank cfg_f{i} rank_{i} = true := by decide +kernel\n")
    count = len(traces) + 2 * len(callbacks)
    outcomes = {}
    checked = list(callbacks)
    if setup is not None:
        name = setup["function"]
        fn = functions[name]
        # Reject cycles before specializing paths.
        ranks(summary.flow.cfg_of_fn(fn))
        proof, outcomes, guards = initialize.project(fn, setup, rules, end["function"])
        parts.append(summary.render_scan(offset + count, proof))
        count += 1
        for bits, lo, hi, cutoff in guards:
            parts.append(f"theorem cert_{offset+count} : Klean.Llvm.Buffer.validGuard "
                         f"(2 ^ {bits}) ({lo}) ({hi}) ({cutoff}) = true := by decide +kernel\n")
            count += 1
        checked.append(name)
    arithmetic = {}
    for name in checked:
        for _, block in functions[name]["blocks"]:
            for ins in block:
                if "flags" not in ins or "lhs" not in ins:
                    continue
                if not re.fullmatch(r"i[1-9][0-9]*", ins["ty"]):
                    raise ValueError("expected a scalar integer binary operation")
                flags = ", ".join(f"{k} := {str(v).lower()}" for k, v in ins["flags"].items())
                op = f".{ins['op']} {{ {flags} }} {ins['ty'][1:]}"
                parts.append(f"theorem cert_{offset+count} (x y : Nat) : "
                             f"Not (Klean.Llvm.evalBinop {op} x y = none) := "
                             f"Klean.Llvm.evalBinop_ne_none_of_opSafeWide {op} x y (by decide +kernel)\n")
                count += 1
                arithmetic[name] = arithmetic.get(name, 0) + 1
    memory = {}
    for name, objects in config["buffers"].items():
        extra, memory[name] = buffer.certificates(functions[name], objects, offset + count)
        parts.extend(extra)
        count += len(extra)
    return "".join(parts), dict(setup=outcomes, buffers=memory, readers=traces,
                                block_bounds=bounds, effects=actions,
                                binary_operations=arithmetic, certificates=count)


def certify(ir, pack):
    names, config = load(pack)
    code, report = obligations(select(ir, names), config)
    cache.run_lean(IMPORTS + cache.SCAN_HEADER + code, report["certificates"], cache.MEMORY_MIB)
    return dict(status="proved", **report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pack", type=Path)
    parser.add_argument("--ir", required=True, type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(certify(args.ir, args.pack), sort_keys=True))
    except (OSError, KeyError, ValueError, TypeError, subprocess.CalledProcessError) as err:
        sys.exit(f"protocol unproved: {err}")


if __name__ == "__main__":
    main()
