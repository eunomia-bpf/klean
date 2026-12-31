"""Match the lock probes by LLVM call, parameter identity and x86 IRQ site."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tomllib

from . import percpu, profiles, trylock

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
            if symbol == PACK["irq"]["acquire"]:
                yield "mask:irq"
                yield "acq:" + kind
                continue
            if symbol == PACK["irq"]["release"]:
                yield "rel:" + kind
                yield "enable:irq"
                continue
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


def evaluate(name, trace, atomic, *, masked=False):
    held = Counter(irq=int(masked))
    conflicts, missing = set(), set()
    for action in trace:
        if action == "sleep":
            conflicts.update(k for k in atomic if held[k])
        elif action == "mask:irq":
            # Unlike irqsave, the _irq pair never remembers the old mask.
            held["irq"] = 1
        elif action == "enable:irq":
            held["irq"] = 0
        elif action.startswith("acq:"):
            held[action[4:]] += 1
        elif action.startswith("rel:"):
            if not held[action[4:]]:
                raise ValueError(f"unmatched release in {name}: {action}")
            held[action[4:]] -= 1
        elif action.startswith("requires:"):
            required = action.removeprefix("requires:")
            if not held[required]:
                missing.add(required)
        else:
            raise ValueError(f"unexpected action in {name}: {action}")
    exit_mask = held.pop("irq")
    if any(held.values()) or exit_mask > int(masked):
        raise ValueError(f"unbalanced probe {name}")
    return [k for k in atomic if k in conflicts], sorted(missing), bool(exit_mask)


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
    attempts = {}
    smp = options.get("CONFIG_SMP") == "y"
    bpf = options.get("CONFIG_BPF_SYSCALL") == "y"
    slots = {}
    for fn in kernel_extract.iter_functions(ir.read_text()):
        name = fn["name"]
        if name in PACK["percpu"]["probes"] and name not in slots:
            slot = percpu.extract(fn, PACK["percpu"], resources, smp)
            # A continuous CPU pin does not make a blocking acquisition safe.
            locks = [a for a in slot["trace"] if a not in ("capture", "use")]
            conflicts, _, _ = evaluate(name, locks, atomic)
            slots[name] = dict(slot, sleep_in_atomic=conflicts)
            continue
        if name in PACK["trylock"]["probes"] and name not in attempts:
            rows = []
            for masked, success, blocks, trace in trylock.paths(fn, PACK, rt):
                conflicts, guards, exit_mask = evaluate(name, trace, atomic, masked=masked)
                if conflicts or exit_mask != masked:
                    raise ValueError(f"{name}: failed to preserve caller state")
                rows.append(dict(masked=masked, success=success, blocks=blocks, trace=trace,
                                 exit_masked=exit_mask, missing_required=guards))
            attempts[name] = rows
            continue
        if name not in PACK["probes"] or name in traces:
            raise ValueError(f"unexpected probe {name}")
        spec = PACK["probes"][name]
        observed = list(events(fn, spec, resources))
        expected = spec.get("trace_rt", spec["trace"]) if rt else spec["trace"]
        if observed != expected:
            raise ValueError(f"unexpected trace for {name}: {observed}")
        trace = []
        for action in observed:
            if action.startswith("acq:") and resources[action[4:]].get("may_sleep"):
                trace.append("sleep")
            trace.append(action)
        conflicts, guards, _ = evaluate(name, trace, atomic)
        if conflicts:
            violations[name] = conflicts
        if guards:
            missing[name] = guards
        traces[name] = trace
    if traces.keys() != PACK["probes"].keys() or attempts.keys() != PACK["trylock"]["probes"].keys():
        raise ValueError("missing lock probe")
    if slots.keys() != PACK["percpu"]["probes"].keys():
        raise ValueError("missing per-CPU probe")
    masked_entry = {}
    for name in PACK["masked_entry"]:
        conflicts, guards, exit_mask = evaluate(name, traces[name], atomic, masked=True)
        if guards:
            raise ValueError(f"{name}: missing guard with IRQs masked at entry")
        masked_entry[name] = dict(exit_masked=exit_mask, sleep_in_atomic=conflicts)
    return dict(preempt_rt=rt, smp=smp, bpf_syscall=bpf, percpu=slots, forbid_while=atomic,
                traces=traces, trylock=attempts,
                sleep_in_atomic=violations, missing_required=missing, masked_entry=masked_entry)


def check_matrix(reports):
    """Compare all lock observations at fixed RT and SMP settings."""
    missing = set(product((False, True), repeat=3))
    evidence = {}
    for report in reports:
        row = report.copy()
        rt, smp, bpf = (row.pop(k) for k in ("preempt_rt", "smp", "bpf_syscall"))
        missing.discard((rt, smp, bpf))
        if evidence.setdefault((rt, smp), row) != row:
            raise ValueError(f"lock evidence differs for RT={rt}, SMP={smp}")
    if missing:
        raise ValueError(f"missing (RT, SMP, BPF syscall) combinations: {sorted(missing)}")


def prove(reports):
    source = (HERE / "Invariance.lean").read_text() + "\nopen LinuxLocks\n"
    names = PACK["probes"].keys()
    for i, sample in enumerate(reports):
        report = sample["locks"]
        t = report["traces"]
        conflicts = report["sleep_in_atomic"]
        missing = report["missing_required"]
        masked = report["masked_entry"]
        attempts = report["trylock"]
        slots = report["percpu"]
        if slots.keys() != PACK["percpu"]["probes"].keys():
            raise ValueError("inconsistent per-CPU coverage")
        if attempts.keys() != PACK["trylock"]["probes"].keys():
            raise ValueError("inconsistent trylock coverage")
        if masked.keys() != set(PACK["masked_entry"]):
            raise ValueError("inconsistent masked entry coverage")
        if t.keys() != names or (conflicts.keys() | missing.keys()) - names:
            raise ValueError("inconsistent lock probe coverage")
        rt = json.dumps(report["preempt_rt"])
        smp = json.dumps(report["smp"])
        bpf = json.dumps(report["bpf_syscall"])
        observed = ", ".join(f"({json.dumps(n)}, {json.dumps(t[n])})" for n in names)
        findings = ", ".join(f"({json.dumps(n)}, {json.dumps(conflicts.get(n, []))}, "
                             f"{json.dumps(missing.get(n, []))})" for n in names)
        callers = ", ".join(
            f"({json.dumps(n)}, {json.dumps(t[n])}, {json.dumps(masked[n]['exit_masked'])}, "
            f"{json.dumps(masked[n]['sleep_in_atomic'])})" for n in PACK["masked_entry"])
        slot_rows = ", ".join(
            f"({json.dumps(n)}, {json.dumps(slots[n]['trace'])}, "
            f"{json.dumps(slots[n]['pin_lost'])}, {json.dumps(slots[n]['sleep_in_atomic'])})"
            for n in PACK["percpu"]["probes"])
        paths = ", ".join(
            "(" + ", ".join(map(json.dumps, [name, row["masked"], row["success"], row["blocks"],
                                             row["trace"], row["exit_masked"],
                                             row["missing_required"]])) + ")"
            for name in PACK["trylock"]["probes"] for row in attempts[name])
        source += f"""
def row_{i} : Sample :=
  ({rt}, {smp}, {bpf}, ⟨{json.dumps(report["forbid_while"])}, [{observed}], [{findings}],
    [{callers}], [{paths}], [{slot_rows}]⟩)

theorem extracted_{i} : row_{i} = ({rt}, {smp}, {bpf}, expected {rt} {smp}) := by rfl
"""
    rows = ", ".join(f"row_{i}" for i in range(len(reports)))
    equalities = ", ".join(f"extracted_{i}" for i in range(len(reports)))
    source += f"""
theorem extracted_matrix : Matrix [{rows}] := by
  intro rt smp bpf e
  simp only [{equalities}]
  cases rt <;> cases smp <;> cases bpf <;> simp

theorem extracted_bpf (rt smp : Bool) :
    ∃ e, (rt, smp, true, e) ∈ [{rows}] ∧ (rt, smp, false, e) ∈ [{rows}] :=
  bpf_invariant extracted_matrix rt smp

open Lean in
#eval show CoreM Unit from do
  for c in [``extracted_matrix, ``extracted_bpf] do
    unless Klean.constantOk (← getEnv) c do throwError "AxiomGate failed on {{c}}"
"""
    source += profiles.theorem(reports, "fun rt smp _ => expected rt smp")
    subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True,
                   stdout=sys.stderr, cwd=ROOT, check=True)
