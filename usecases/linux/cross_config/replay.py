"""Match the lock probes by LLVM call, parameter identity and x86 IRQ site."""

from collections import Counter
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import kernel_extract

PACK = tomllib.loads((HERE / "locks.toml").read_text())


def events(fn, spec, resources):
    if len(fn["blocks"]) != 1 or fn["blocks"][0][1][-1]["op"] != "ret":
        raise ValueError(f"expected a single returning block in {fn['name']}")
    params = dict(zip(fn["pnames"], spec["params"], strict=True))
    irqsave = PACK["irqsave"]
    saved = []
    explicit_mask = False
    for ins in fn["blocks"][0][1][:-1]:
        if ins["op"] == "call_asm":
            kind, symbol = "irq", ins["site"]["kind"]
            # Explicit cli/sti cannot save or restore a surrounding mask.
            expected = resources[kind]["release" if explicit_mask else "acquire"]
            if saved or symbol != expected:
                raise ValueError(f"{fn['name']}: unexpected IRQ transition")
            explicit_mask = not explicit_mask
        elif ins["op"] == "call":
            symbol = ins["callee"]
            if symbol in PACK["sleep"] and not ins["args"]:
                yield "sleep"
                continue
            args = ins["args"]
            if symbol in PACK["requires"] and not args:
                yield "requires:" + PACK["requires"][symbol]
                continue
            if symbol == irqsave["release"]:
                if not saved or args != saved[-1]:
                    raise ValueError(f"{fn['name']}: wrong IRQ restore lock or flags")
                saved.pop()
                yield "rel:" + params[args[0]]
                yield "rel:irq"
                continue
            if len(args) != 1 or args[0] not in params:
                raise ValueError(f"unexpected arguments to {symbol}")
            kind = params[args[0]]
            if symbol == irqsave["acquire"]:
                if not ins["result"]:
                    raise ValueError(f"{fn['name']}: missing IRQ flags")
                saved.append([args[0], ins["result"]])
                yield "acq:irq"
                yield "acq:" + kind
                continue
        else:
            raise ValueError(f"unexpected operation in {fn['name']}: {ins['op']}")
        rule = resources[kind]
        if symbol == rule["acquire"]:
            yield "acq:" + kind
        elif symbol == rule["release"]:
            yield "rel:" + kind
        else:
            raise ValueError(f"unexpected {kind} operation in {fn['name']}: {symbol}")
    if saved:
        raise ValueError(f"{fn['name']}: missing IRQ restore")


def extract(work, options, command):
    rt = options.get("CONFIG_PREEMPT_RT") == "y"
    overlay = PACK["preempt_rt"] if rt else {}
    resources = PACK["resources"] | overlay.get("resources", {})
    atomic = overlay.get("forbid_while", PACK["forbid_while"])
    ir = work / "locks.ll"
    status, error = kernel_extract.emit_ll(shlex.join(command), work, str(ir))
    if status:
        raise ValueError(error)
    traces, violations, missing = {}, {}, {}
    for fn in kernel_extract.iter_functions(ir.read_text()):
        name = fn["name"]
        if name not in PACK["probes"] or name in traces:
            raise ValueError(f"unexpected probe {name}")
        spec = PACK["probes"][name]
        observed = list(events(fn, spec, resources))
        expected = spec.get("trace_rt", spec["trace"]) if rt else spec["trace"]
        if observed != expected:
            raise ValueError(f"unexpected trace for {name}: {observed}")
        trace, held = [], Counter()
        for action in observed:
            if action == "sleep" or (action.startswith("acq:") and
                                     resources[action[4:]].get("may_sleep")):
                trace.append("sleep")
                if conflict := [kind for kind in atomic if held[kind]]:
                    violations[name] = conflict
            if action.startswith("acq:"):
                held[action[4:]] += 1
            elif action.startswith("rel:"):
                if not held[action[4:]]:
                    raise ValueError(f"unmatched release in {name}: {action}")
                held[action[4:]] -= 1
            elif action.startswith("requires:"):
                required = action.removeprefix("requires:")
                if not held[required]:
                    missing[name] = [required]
            if action != "sleep":
                trace.append(action)
        if any(held.values()):
            raise ValueError(f"unbalanced probe {name}")
        traces[name] = trace
    if traces.keys() != PACK["probes"].keys():
        raise ValueError("missing lock probe")
    return dict(preempt_rt=rt, forbid_while=atomic, traces=traces,
                sleep_in_atomic=violations, missing_required=missing)


def prove(reports):
    # Keep names attached to the traces and independently replay both findings.
    if {r["preempt_rt"] for r in reports} != {False, True}:
        raise ValueError("both RT and non-RT traces are required")
    source = (HERE / "Invariance.lean").read_text() + "\nopen LinuxLocks\n"
    names = PACK["probes"].keys()
    for i, report in enumerate(reports):
        t = report["traces"]
        conflicts = report["sleep_in_atomic"]
        missing = report["missing_required"]
        if t.keys() != names or (conflicts.keys() | missing.keys()) - names:
            raise ValueError("inconsistent lock probe coverage")
        rt = json.dumps(report["preempt_rt"])
        observed = ", ".join(f"({json.dumps(n)}, {json.dumps(t[n])})" for n in names)
        findings = ", ".join(f"({json.dumps(n)}, {json.dumps(conflicts.get(n, []))}, "
                             f"{json.dumps(missing.get(n, []))})" for n in names)
        source += f"""
theorem extracted_{i} : atomicKinds {rt} = {json.dumps(report['forbid_while'])} ∧
    probes {rt} = [{observed}] ∧ findings {rt} = [{findings}] := by decide
open Lean in
#eval show CoreM Unit from do
  unless Klean.constantOk (← getEnv) ``extracted_{i} do throwError "AxiomGate failed"
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True,
                   stdout=sys.stderr, cwd=ROOT, check=True)
