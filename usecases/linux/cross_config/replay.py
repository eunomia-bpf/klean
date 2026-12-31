"""Match the lock probes by LLVM call, parameter identity and x86 IRQ site."""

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
    for ins in fn["blocks"][0][1][:-1]:
        if ins["op"] == "call_asm":
            kind, symbol = "irq", ins["site"]["kind"]
        elif ins["op"] == "call":
            symbol = ins["callee"]
            if symbol in PACK["sleep"] and not ins["args"]:
                yield "sleep"
                continue
            if len(ins["args"]) != 1 or ins["args"][0] not in params:
                raise ValueError(f"unexpected arguments to {symbol}")
            kind = params[ins["args"][0]]
        else:
            raise ValueError(f"unexpected operation in {fn['name']}: {ins['op']}")
        rule = resources[kind]
        if symbol == rule["acquire"]:
            yield "acq:" + kind
        elif symbol == rule["release"]:
            yield "rel:" + kind
        else:
            raise ValueError(f"unexpected {kind} operation in {fn['name']}: {symbol}")


def extract(work, options, command):
    rt = options.get("CONFIG_PREEMPT_RT") == "y"
    overlay = PACK["preempt_rt"] if rt else {}
    resources = PACK["resources"] | overlay.get("resources", {})
    atomic = overlay.get("forbid_while", PACK["forbid_while"])
    ir = work / "locks.ll"
    status, error = kernel_extract.emit_ll(shlex.join(command), work, str(ir))
    if status:
        raise ValueError(error)
    traces, violations = {}, {}
    for fn in kernel_extract.iter_functions(ir.read_text()):
        name = fn["name"]
        if name not in PACK["probes"] or name in traces:
            raise ValueError(f"unexpected probe {name}")
        spec = PACK["probes"][name]
        observed = list(events(fn, spec, resources))
        if observed != spec["trace"]:
            raise ValueError(f"unexpected trace for {name}: {observed}")
        trace, held = [], set()
        for action in observed:
            if action == "sleep" or (action.startswith("acq:") and
                                     resources[action[4:]].get("may_sleep")):
                trace.append("sleep")
                if conflict := held.intersection(atomic):
                    violations[name] = sorted(conflict)
            if action.startswith("acq:"):
                held.add(action[4:])
            elif action.startswith("rel:"):
                held.remove(action[4:])
            if action != "sleep":
                trace.append(action)
        if held:
            raise ValueError(f"unbalanced probe {name}")
        traces[name] = trace
    if traces.keys() != PACK["probes"].keys():
        raise ValueError("missing lock probe")
    return dict(preempt_rt=rt, forbid_while=atomic, traces=traces, sleep_in_atomic=violations)


def prove(reports):
    # Check the extracted lists against the exact inputs of the four theorems.
    if {r["preempt_rt"] for r in reports} != {False, True}:
        raise ValueError("both RT and non-RT traces are required")
    source = (HERE / "Invariance.lean").read_text() + "\nopen LinuxLocks\n"
    for i, report in enumerate(reports):
        t = report["traces"]
        rt = json.dumps(report["preempt_rt"])
        observed = [t["spin_then_raw"], t["raw_then_spin"], t["irq_then_spin"], t["raw_sleep"]]
        source += f"""
theorem extracted_{i} : atomicKinds {rt} = {json.dumps(report['forbid_while'])} ∧
    ({json.dumps(observed)} : List Trace) =
    [spin {rt} (raw []), raw (spin {rt} []), irq (spin {rt} []), raw ["sleep"]] := by decide
open Lean in
#eval show CoreM Unit from do
  unless Klean.constantOk (← getEnv) ``extracted_{i} do throwError "AxiomGate failed"
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True,
                   stdout=sys.stderr, cwd=ROOT, check=True)
