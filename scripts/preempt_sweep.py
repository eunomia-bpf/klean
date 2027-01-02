"""Replay the guarded baseline, then search only entries without a receipt.

Use the same extracted .ll directory and fixed-address image for both passes.
The additional search uses triton-library 1.0.0rc4. Only the original Flow
and machine proofs count. A failed search does not disprove a return.

python3 scripts/preempt_sweep.py /path/to/vmlinux --ir /path/to/ir \
    --pack tests/extractor/preempt.toml --work /tmp/replay --output /tmp/replay.json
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
    counts = Counter(dict.fromkeys(("direct_calls", "calls_while_held", "balanced_nested",
                                    "locked", "switch", "repeated_condition", "over_two_blocks"), 0))
    for r in receipts:
        calls = r.get("calls", [])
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


def proposals(elf, image, rows, covered):
    table = linked.instructions(elf)
    _, loads, _ = linked.translated.layout(image.data)
    wanted = {n: 2 for n in rows}
    wanted.update({obj: 1 for _, (obj, _, _) in rows.values()})
    for _, words in table.values():
        if words[0] == "call" and len(words) > 2 and words[2].startswith("<"):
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
            walkers[addr] = preempt_paths.walker(table, by_addr, addr)
        view = linked.boolean_branches(source)
        for pcs, seed in walkers[addr](fn["addr"]):
            match = preempt_paths.caller_events(table, pcs, fn, by_addr, addr)
            if not match:
                continue
            cuts, events, stores, callees, spills, zeros = match
            path = preempt_paths.match_route(view, row, obj, key, events, stores, spills, zeros)
            if not path:
                continue
            lo = min(pcs)
            hi = max(pc + len(table[pc][0]) for pc in pcs)
            j = linked.translated.executable(loads, lo, hi - lo)
            if j is None:
                continue
            chunks = [table[p][0] for p in pcs]
            literal = linked.plan_literal(table, pcs, cuts, callees)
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


def replay_extra(attempts, offset, work):
    probe = work / "Inputs.lean"
    with probe.open("w") as out:
        out.write("import Solver.EndToEnd.LinkedCounter\n" + SAMPLE)
        for i, ((_, _, fn, slot, _, literal, _, (args, data)), _) in enumerate(attempts):
            pc, addr = fn["addr"], slot["addr"]
            out.write(f"def q{i} : Plan := {literal}\n"
                      f"#eval domain q{i} {pc} {addr} (sample {pc} {addr} {args} {data})\n")
    answers = lean(probe, work).splitlines()
    extra = []
    proof = work / "Extended.lean"
    with proof.open("w") as out:
        out.write(linked.HEADER + SAMPLE)
        for (proposal, receipt), answer in zip(attempts, answers, strict=True):
            if answer == "false":
                continue
            if answer != "true":
                raise ValueError(answer)
            i = offset + len(extra)
            out.write(linked.fast_certificate(i, *proposal))
            extra.append(dict(receipt, theorem=f"counter{i}", domain=f"Fast.domain plan{i}"))
    lean(proof, work)
    return extra, sha256(proof.read_bytes()).hexdigest()


def sweep(elf, ir, pack, work):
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
    receipts = prior + extra
    if len({r["pc"] for r in receipts}) != len(receipts):
        raise ValueError("duplicate guarded entry")
    if elf.read_bytes() != image.data or pack.read_bytes() != pack_data:
        raise ValueError("inputs changed during replay")
    return dict(property=baseline["property"], elf_sha256=baseline["elf_sha256"],
                pack_sha256=baseline["pack_sha256"], baseline_proof=baseline["proof_sha256"],
                extension_proof=proof, statuses=statuses, extracted=sum(statuses.values()),
                active_functions=sum(statuses.values()) - statuses["inactive"],
                active_certificates=statuses["candidate"], baseline=len(prior), added=len(extra),
                retained=len(prior), closed=len(receipts), classes=breakdown(receipts, rows),
                baseline_classes=breakdown(prior, rows), additional_classes=breakdown(extra, rows),
                receipts=receipts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    for name in ("ir", "pack", "work", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    result = sweep(args.elf, args.ir, args.pack, args.work.resolve())
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "receipts"}))
