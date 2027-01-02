"""Replay the guarded baseline, then search only entries without a receipt.

Use the same extracted .ll directory and fixed-address image throughout.
The additional search uses triton-library 1.0.0rc4. Every proposal needs
the original Flow certificate and a fetched machine execution. A failed
search does not disprove a return.

python3 scripts/preempt_sweep.py /path/to/vmlinux --ir /path/to/ir \
    --pack tests/extractor/preempt.toml --work /tmp/replay --output /tmp/replay.json

Pass --prior with the previous full sweep to compare every retained receipt.
Use --ledger to write the compact identity list. Scheduled.lean in the work
directory contains the additional ELF replay proofs.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests/resource"))
import guarded_replay
from guarded_replay import linked
import preempt_paths

SAMPLE = """
open Solver.EndToEnd LinkedCounter.Fast X86
def sample (pc slot : Val) (args : List Val) (words : List (Val × Val)) : LinkedCounter.Arch :=
  let mem := words.foldl (fun m w => m.writeSize .b w.1 w.2) Mem.empty
  let data := mem.writeSize .q slot 1
  ⟨{ rip := pc, regs := { rsp := 65536, rdi := args[0]!, rsi := args[1]!,
                          rdx := args[2]!, rcx := args[3]!, r8 := args[4]!, r9 := args[5]! },
     mem := data }, .kernel, fun _ => 0, fun _ => 0, 0, false, []⟩
"""


def inventory(ir, pack):
    """Count rejected active functions too, before filtering ambiguous names."""
    rules = linked.summary.load_pack(pack)
    names, statuses, candidates = Counter(), Counter(), {}
    for path in sorted(ir.rglob("*.ll")):
        text = path.read_text()
        rows = list(linked.summary.summarize(text, rules))
        statuses.update(r["status"] for r in rows)
        names.update(r["name"] for r in rows)
        if not any(r["status"] == "candidate" for r in rows):
            continue
        for fn, row in zip(linked.summary.extract.iter_functions(text), rows, strict=True):
            if pair := linked.pair(fn, row, rules):
                candidates[row["name"]] = row, pair
    return statuses, {n: r for n, r in candidates.items() if names[n] == 1}


def breakdown(receipts, rows):
    counts = Counter(dict.fromkeys(("direct_calls", "tail_transfers", "calls_while_held", "balanced_nested",
                                    "locked", "switch", "repeated_condition", "over_two_blocks"), 0))
    for r in receipts:
        calls = [call for call in r.get("calls", []) if not call.get("tail")]
        counts["tail_transfers"] += len(calls) < len(r.get("calls", []))
        counts["direct_calls"] += bool(calls)
        counts["calls_while_held"] += any(c["held"] for c in calls)
        counts["balanced_nested"] += bool(r.get("nested_updates"))
        raw = bytes.fromhex(r["bytes"])
        offset = 0
        for size in r.get("lengths", []):
            if raw[offset] == 0xf0:
                counts["locked"] += 1
                break
            offset += size
        _, (_, _, fn) = rows[r["symbol"]]
        terms = [fn["blocks"][b][1][-1] for part in r.get("blocks", []) for b in part]
        tests = [t["cond"] for t in terms if t["op"] == "cbr"]
        counts["switch"] += any(t["op"] == "switch" for t in terms)
        counts["repeated_condition"] += len(tests) != len(set(tests))
        counts["over_two_blocks"] += len(terms) > 2
    return dict(counts)


def proposals(elf, image, rows, covered, *, scheduled=False):
    table = linked.instructions(elf)
    _, loads, _ = linked.translated.layout(image.data)
    wanted = {n: 2 for n in rows}
    wanted.update({obj: 1 for _, (obj, _, _) in rows.values()})
    for _, words in table.values():
        transfer = words[0] == "call" or (scheduled and words[0] == "jmp")
        if transfer and len(words) > 2 and words[2].startswith("<"):
            wanted.setdefault(words[2][1:-1], 2)
    symbols = linked.linked_array.symbols(image, wanted, strict=False)
    by_addr = {s["addr"]: s for n, s in symbols.items() if wanted[n] == 2}
    walkers = {}
    for name, (row, (obj, key, source)) in rows.items():
        fn, slot = symbols.get(name), symbols.get(obj)
        if not fn or not slot or slot["size"] != 8 or hex(fn["addr"]) in covered:
            continue
        addr = slot["addr"]
        if addr not in walkers:
            walkers[addr] = preempt_paths.walker(table, by_addr, addr, scheduled=scheduled)
        view = linked.boolean_branches(source)
        if scheduled:
            view = preempt_paths.interrupt_view(view)
        for pcs, seed in walkers[addr](fn["addr"], depth=7 if scheduled else 5):
            if scheduled:
                match = preempt_paths.scheduled_events(table, pcs, fn, by_addr, addr)
                if not match:
                    continue
                cuts, callees, calls, nested, args = match
            else:
                match = preempt_paths.caller_events(table, pcs, fn, by_addr, addr)
                if not match:
                    continue
                cuts, events, stores, callees, spills, zeros = match
                args = events, stores, spills, zeros
            path = preempt_paths.match_route(view, row, obj, key, *args)
            if not path:
                continue
            lo = min(pcs)
            hi = max(pc + len(table[pc][0]) for pc in pcs)
            j = linked.translated.executable(loads, lo, hi - lo)
            if j is None:
                continue
            chunks = [table[p][0] for p in pcs]
            literal = linked.plan_literal(table, pcs, cuts, callees)
            if not scheduled:
                calls = [dict(pc=hex(pcs[k]), callee=c["name"], entry=hex(c["addr"]),
                              held=cuts[0] < k < cuts[1])
                         for k, c in zip((k for k, pc in enumerate(pcs) if table[pc][1][0] == "call"),
                                         callees, strict=True)]
                nested = [hex(p) for k, p in enumerate(pcs)
                          if k not in cuts and linked.counter_op(table[p][0], p, addr)]
            receipt = dict(symbol=name, ir_hash=row["ir_hash"], resource=key,
                           pc=hex(fn["addr"]), size=fn["size"], counter=obj, slot=hex(addr),
                           bytes=b"".join(chunks).hex(), pcs=list(map(hex, pcs)),
                           lengths=list(map(len, chunks)), blocks=path, calls=calls,
                           nested_updates=nested, witness=seed, residual=[])
            yield (row, key, fn, slot, j, literal, path, seed), receipt
            break


def lean(path, work):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, (str(work), os.getenv("LEAN_PATH")))))
    result = subprocess.run(["lake", "env", "lean", "-j1", "-M4096", "-DwarningAsError=true", path],
                            cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise ValueError(result.stdout)
    return result.stdout


def scheduled_certificate(i, row, key, fn, slot, j, literal, route, seed):
    args, data = seed
    before, after = route
    return linked.summary.render(i, row["proof"]) + f"""
def plan{i} : CounterSchedule.Plan := {literal}
theorem counter{i} : CounterSchedule.Receipt binary {linked.linked_array.literal(fn)}
    {linked.linked_array.literal(slot)} CounterReplay.checked plan{i}
    cfg_f{i} ⟨{before}, {after}⟩ {json.dumps(key)} :=
  CounterSchedule.replay virtParsed virt{j}Valid virt{j}Mem
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (EnvSpec.Flow.check_sound cert_{i}).1 (by decide +kernel)
    (sample {fn['addr']} {slot['addr']} {args} {data}) (by decide +kernel)

run_cmd do
  let env ← Lean.getEnv
  unless Klean.constantOk env ``counter{i} do throwError "counter audit failed"
  for (src, target) in [
      (``counter{i}, ``CounterSchedule.replay),
      (``CounterSchedule.replay, ``CounterSchedule.interleaved),
      (``CounterSchedule.interleaved, ``CounterTransfer.Route.sound),
      (``CounterSchedule.interleaved, ``CounterTransfer.transfer),
      (``CounterTransfer.transfer, ``Solver.Resource.Shared.stateInterp_update),
      (``CounterTransfer.transfer, ``CounterTransfer.moves),
      (``CounterTransfer.transfer, ``CounterTransfer.reducible),
      (``CounterTransfer.moves, ``MoverLogic.right_commute_state),
      (``CounterTransfer.reducible, ``MoverLogic.thread_effect_reducible)] do
    let some (.thmInfo th) := env.find? src | throwError "missing theorem {{src}}"
    unless th.value.getUsedConstants.contains target do
      throwError "missing proof dependency {{src}} -> {{target}}"
"""


def replay_extra(attempts, offset, work, *, scheduled=False):
    if scheduled:
        source = ROOT / "tests/resource/CounterReplay.lean"
        subprocess.run(["lake", "env", "lean", "-j1", "-M4096", "-DwarningAsError=true",
                        f"--root={source.parent}", "-o", work / "CounterReplay.olean", source],
                       cwd=ROOT, check=True)
    probe = work / ("Schedules.lean" if scheduled else "Inputs.lean")
    module = "CounterReplay" if scheduled else "Solver.EndToEnd.LinkedCounter"
    plan = "Solver.Certificate.CounterSchedule.Plan" if scheduled else "Plan"
    domain = "Solver.Certificate.CounterSchedule.domain CounterReplay.checked" if scheduled else "domain"
    with probe.open("w") as out:
        out.write(f"import {module}\n" + SAMPLE)
        for i, ((_, _, fn, slot, _, literal, _, (args, data)), _) in enumerate(attempts):
            pc, addr = fn["addr"], slot["addr"]
            out.write(f"def q{i} : {plan} := {literal}\n"
                      f"#eval {domain} q{i} {pc} {addr} (sample {pc} {addr} {args} {data})\n")
    answers = lean(probe, work).splitlines()
    extra = []
    proof = work / ("Scheduled.lean" if scheduled else "Extended.lean")
    emit = scheduled_certificate if scheduled else linked.fast_certificate
    with proof.open("w") as out:
        if scheduled:
            out.write("import CounterReplay\n")
        out.write(linked.HEADER + SAMPLE)
        for (proposal, receipt), answer in zip(attempts, answers, strict=True):
            if answer == "false":
                continue
            if answer != "true":
                raise ValueError(answer)
            i = offset + len(extra)
            out.write(emit(i, *proposal))
            if scheduled:
                extra.append(dict(receipt, theorem=f"counter{i}", contract="interleaved",
                                  domain=f"CounterSchedule.domain CounterReplay.checked plan{i}"))
            else:
                extra.append(dict(receipt, theorem=f"counter{i}", contract="sequential",
                                  domain=f"Fast.domain plan{i}"))
    lean(proof, work)
    return extra, sha256(proof.read_bytes()).hexdigest()


def compare_prior(previous, receipts):
    """Require exact receipt equality, including witnesses, walks and names."""
    # In-memory tuples become arrays in a saved receipt.
    actual = {r["pc"]: r for r in json.loads(json.dumps(receipts))}
    # Older reports predate the explicit contract field (#1728).
    # The fast receipts have a domain. Only the original straight-line
    # proof lacks one and supplies the preemption adequacy theorem.
    for saved in previous:
        live = actual.get(saved["pc"])
        if live and "contract" not in saved:
            expected = "sequential" if "domain" in saved else "preempted"
            if live.get("contract") == expected:
                del live["contract"]
    if (len(actual) != len(receipts) or len(previous) != len(actual)
            or len({r["pc"] for r in previous}) != len(previous)
            or any(actual.get(r["pc"]) != r for r in previous)):
        raise ValueError("guarded receipt regression")


def _receipt_identities(receipts):
    """Return the checked-in ledger lists: unique (pc, theorem) identities.

    The baseline partition is the first ``retained`` receipts of a sweep;
    the addition is every later receipt.  The two lists must be disjoint:
    an entry present in both would let a summary count it twice, so the
    sweep rejects it before anything is published.
    """
    seen = {}
    for r in receipts:
        key = (r["pc"], r["theorem"])
        if key in seen:
            raise ValueError(f"duplicate guarded identity {key}")
        seen[key] = r
    return seen


def ledger(report):
    receipts = report["receipts"]
    _receipt_identities(receipts)
    rows = [[r["symbol"], r["pc"], r["ir_hash"], r["theorem"]] for r in receipts]
    cut = report["retained"]
    return dict(elf_sha256=report["elf_sha256"], pack_sha256=report["pack_sha256"],
                extracted=report["extracted"], active_functions=report["active_functions"],
                active_certificates=report["active_certificates"], closed=len(receipts),
                fields=["symbol", "pc", "ir_hash", "theorem"],
                retained=rows[:cut], added=rows[cut:], interleaved=report["interleaved"])


def validate_preemption_ledger(data):
    """Validate a checked-in ``preemption-identities.json``.

    A ledger must describe a unique identity set: every receipt is keyed
    by its ``(pc, theorem)`` pair, ``baseline`` and ``added`` count
    disjoint receipt lists, and ``closed`` is the size of the union of
    the two lists, never the sum of two lists that overlap.  No string
    in the ledger may be a local absolute generation path.
    """
    required = {"property", "elf_sha256", "pack_sha256", "baseline_proof",
                "extension_proof", "statuses", "extracted", "active_functions",
                "active_certificates", "baseline", "added", "closed", "total",
                "classes", "baseline_classes", "additional_classes",
                "baseline_receipts", "additional_receipts", "interleaved_examples",
                "sources"}
    missing = required - set(data)
    if missing:
        raise ValueError(f"preemption ledger missing fields: {sorted(missing)}")

    def walk(value, path=""):
        if isinstance(value, dict):
            for k, v in value.items():
                yield from walk(v, f"{path}/{k}")
        elif isinstance(value, list):
            for i, v in enumerate(value):
                yield from walk(v, f"{path}[{i}]")
        elif isinstance(value, str) and value.startswith("/"):
            yield path, value

    for path, value in walk(data):
        raise ValueError(f"preemption ledger carries absolute path at {path}: {value}")

    for name in ("baseline_receipts", "additional_receipts"):
        receipts = data[name]
        for r in receipts:
            for field in ("symbol", "theorem", "pc"):
                if field not in r:
                    raise ValueError(f"{name} receipt missing {field}: {r!r}")
    baseline = data["baseline_receipts"]
    additional = data["additional_receipts"]
    if data["baseline"] != len(baseline):
        raise ValueError(f"baseline field {data['baseline']} != {len(baseline)} receipts")
    if data["added"] != len(additional):
        raise ValueError(f"added field {data['added']} != {len(additional)} receipts")
    if data["total"] != data["active_certificates"]:
        raise ValueError("total must equal active_certificates")

    def key(r):
        return (r["pc"], r["theorem"])

    baseline_keys = [key(r) for r in baseline]
    additional_keys = [key(r) for r in additional]
    if len(set(baseline_keys)) != len(baseline_keys):
        raise ValueError("duplicate identity in baseline_receipts")
    if len(set(additional_keys)) != len(additional_keys):
        raise ValueError("duplicate identity in additional_receipts")
    overlap = set(baseline_keys) & set(additional_keys)
    if overlap:
        raise ValueError(f"receipts counted in both lists: {sorted(overlap)[:3]}")
    if data["closed"] != len(baseline) + len(additional):
        raise ValueError(f"closed field {data['closed']} != unique receipts "
                         f"{len(baseline) + len(additional)}")
    if data["closed"] > data["total"]:
        raise ValueError("closed exceeds active certificates")
    for field in ("classes", "baseline_classes", "additional_classes"):
        if set(data[field]) != {"direct_calls", "calls_while_held",
                                "balanced_nested", "locked", "switch",
                                "repeated_condition", "over_two_blocks"}:
            raise ValueError(f"{field} keys do not match the sweep breakdown")
    for k, v in data["baseline_classes"].items():
        if data["classes"][k] != v + data["additional_classes"][k]:
            raise ValueError(f"{k}: classes != baseline_classes + additional_classes")
    if sum(data["statuses"].values()) != data["extracted"]:
        raise ValueError("statuses do not sum to extracted")
    if data["active_functions"] != data["extracted"] - data["statuses"]["inactive"]:
        raise ValueError("active_functions != extracted - inactive")
    return True


def write_ledger(path, report):
    # Keep one identity per line for review.
    with path.open("w") as out:
        print("{", file=out)
        for i, (key, value) in enumerate(ledger(report).items()):
            if i:
                print(",", file=out)
            out.write(f'  "{key}": ')
            if key in ("retained", "added", "interleaved"):
                out.write("[\n    " + ",\n    ".join(map(json.dumps, value)) + "\n  ]")
            else:
                out.write(json.dumps(value))
        print("\n}", file=out)


def sweep(elf, ir, pack, work, previous=None):
    image = linked.linked_array.Elf(elf)
    pack_data = pack.read_bytes()
    baseline = linked.replay(elf, ir, pack, work, examples=guarded_replay.entry_examples)
    prior = baseline["receipts"]
    covered = {r["pc"] for r in prior}
    print(f"Baseline replay accepted {len(prior)} entries", file=sys.stderr, flush=True)
    statuses, rows = inventory(ir, pack)
    if (sum(statuses.values()) != baseline["tiers"]["Extracted"]
            or statuses["candidate"] != baseline["profile"]["active"]
            or any(rows[r["symbol"]][0]["ir_hash"] != r["ir_hash"] for r in prior)):
        raise ValueError("inconsistent SSA inventory")
    attempts = list(proposals(elf, image, rows, covered))
    print(f"Replaying {len(attempts)} additional proposals", file=sys.stderr, flush=True)
    extra, proof = replay_extra(attempts, len(prior), work)
    retained = prior + extra
    if previous is not None:
        compare_prior(previous["receipts"], retained)
    covered = {r["pc"] for r in retained}
    attempts = list(proposals(elf, image, rows, covered, scheduled=True))
    print(f"Replaying {len(attempts)} scheduled proposals", file=sys.stderr, flush=True)
    added, scheduled_proof = replay_extra(attempts, len(retained), work, scheduled=True)
    receipts = retained + added
    if len({r["pc"] for r in receipts}) != len(receipts):
        raise ValueError("duplicate guarded entry")
    if elf.read_bytes() != image.data or pack.read_bytes() != pack_data:
        raise ValueError("inputs changed during replay")
    return dict(property=baseline["property"], elf_sha256=baseline["elf_sha256"],
                pack_sha256=baseline["pack_sha256"], baseline_proof=baseline["proof_sha256"],
                extension_proof=proof, statuses=statuses, extracted=sum(statuses.values()),
                active_functions=sum(statuses.values()) - statuses["inactive"],
                active_certificates=statuses["candidate"], baseline=len(retained), added=len(added),
                scheduled_proof=scheduled_proof,
                interleaved=[r["symbol"] for r in receipts
                             if r.get("contract") in ("preempted", "interleaved")],
                retained=len(retained), closed=len(receipts), classes=breakdown(receipts, rows),
                baseline_classes=breakdown(retained, rows), additional_classes=breakdown(added, rows),
                receipts=receipts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    for name in ("ir", "pack", "work", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--prior", type=Path)
    parser.add_argument("--ledger", type=Path)
    args = parser.parse_args()
    previous = json.loads(args.prior.read_text()) if args.prior else None
    result = sweep(args.elf, args.ir, args.pack, args.work.resolve(), previous)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    if args.ledger:
        write_ledger(args.ledger, result)
    print(json.dumps({k: v for k, v in result.items() if k != "receipts"}))
