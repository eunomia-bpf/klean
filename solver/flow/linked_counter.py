"""Bind a guarded SSA counter pair to an x86-64 ELF entry and its fast return."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

import summary

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import linked_array
import translated


def pair(fn, row, rules):
    """Require the DEC zero output to select the cold arm, with a bare false return."""
    if row["status"] != "candidate" or row["proof"][2:] != [[], []]:
        return
    cfg = row["proof"][0]
    entry = cfg["entry"]
    actions = row["flow_actions"]
    if len(actions) != 3 or not actions[1][1].startswith("acq:"):
        return
    key = actions[1][1][4:]
    if actions != [(entry, op + key) for op in ("ban:", "acq:", "rel:")]:
        return
    blocks = fn["blocks"]
    body = [ins for ins in blocks[entry][1]
            if ins.get("site", {}).get("kind") != "emptyMemoryClobber"]
    if [ins["op"] for ins in body] != ["call_asm", "call_asm", "icmp", "call", "trunc", "cbr"]:
        return
    up, down, test, assume, trunc, branch = body
    left, right = up["site"], down["site"]
    selector = summary.extract.asm_selector(left)
    if len(selector) != 3 or selector[2] != "inc" or selector[:2] not in rules:
        return
    if (summary.extract.asm_selector(right) != (*selector[:2], "dec")
            or (left["text"], right["text"]) != ("incq %gs:$0", "decq %gs:$0")
            or left["constraints"] != "=*m,*m,~{dirflag},~{fpsr},~{flags}"
            or right["constraints"] != "=*m,={@cce},*m,~{memory},~{dirflag},~{fpsr},~{flags}"
            or left["signature"] != "void" or right["signature"] != "i8"
            or left["flags"] or right["flags"] != ["sideeffect"]
            or left["operands"] != right["operands"]
            or left["operands"] != [f"ptr nonnull elementtype(i64) @{selector[1]}"] * 2):
        return
    if (not down["result"] or test["pred"] != "ult" or test["ty"] != "i8"
            or test["lhs"] != down["result"] or test["rhs"] != "2"
            or assume["callee"] != "llvm.assume" or assume["args"] != [test["result"]]
            or trunc["from"] != "i8" or trunc["to"] != "i1" or trunc["v"] != down["result"]
            or branch["cond"] != trunc["result"] or branch["t"] == branch["f"]):
        return
    for dst, (label, block) in enumerate(blocks):
        if "%" + label == branch["f"] and len(block) == 1 and block[0]["op"] == "ret":
            return selector[1], key, dst


def candidates(ir, rules):
    names, proposed = Counter(), []
    for path in sorted(ir.rglob("*.ll")):
        text = path.read_text()
        rows = list(summary.summarize(text, rules))
        names.update(row["name"] for row in rows)
        if not any(len(row["flow_actions"]) == 3 for row in rows):
            continue
        for fn, row in zip(summary.extract.iter_functions(text), rows, strict=True):
            if match := pair(fn, row, rules):
                proposed.append((row, match))
    return sum(names.values()), [(r, m) for r, m in proposed if names[r["name"]] == 1]


def prefix(elf, loads, name, obj):
    try:
        syms = linked_array.symbols(elf, {name: 2, obj: 1})
    except ValueError:
        return
    fn, counter = syms[name], syms[obj]
    pc = fn["addr"]
    j = translated.executable(loads, pc, 23)
    if j is None or fn["size"] < 23 or counter["size"] != 8:
        return
    start, base, *_ = loads[j]
    offset = start + pc - base
    raw = elf.data[offset:offset + 23]
    if (raw[:8] != bytes.fromhex("f30f1efa6548ff05") or raw[12:16] != bytes.fromhex("6548ff0d")
            or raw[20:21] != b"\x74" or raw[22:] != b"\xc3"):
        return
    # Propose both displacements from the named object. Lean checks the
    # decoded operands independently against that symbol and the loaded bytes.
    inc, dec = ((counter["addr"] - pc - n) % (1 << 64) for n in (12, 20))
    jump = int.from_bytes(raw[21:22], "little", signed=True) % (1 << 64)
    chunks = [list(raw[a:b]) for a, b in ((0, 4), (4, 12), (12, 20), (20, 22), (22, 23))]
    return fn, counter, chunks, j, inc, dec, jump


HEADER = """import ElfData
import EnvSpec.Flow
import Solver.EndToEnd.LinkedCounter
import Solver.AxiomGate
open Klean.Flow Solver.Certificate Solver.EndToEnd
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
"""


def certificate(i, row, key, dst, proposal):
    fn, obj, chunks, j, inc, dec, jump = proposal
    return summary.render(i, row["proof"]) + f"""
theorem counter{i} : LinkedCounter.Receipt binary {linked_array.literal(fn)}
    {linked_array.literal(obj)} {chunks} cfg_f{i} {dst} {json.dumps(key)} :=
  LinkedCounter.replay virtParsed virt{j}Valid virt{j}Mem
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (LinkedCounter.closed {inc} {dec} {jump} (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (EnvSpec.Flow.check_sound cert_{i}).1
      (key := {json.dumps(key)}) (by decide +kernel))
    (LinkedCounter.preempt {inc} {dec} {jump} (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
run_cmd do
  let env ← Lean.getEnv
  unless Klean.constantOk env ``counter{i} do throwError "counter audit failed"
  for (src, target) in [
      (``counter{i}, ``LinkedCounter.replay),
      (``counter{i}, ``LinkedCounter.closed),
      (``counter{i}, ``LinkedCounter.preempt),
      (``LinkedCounter.preempt, ``Solver.Resource.Shared.adequate),
      (``LinkedCounter.closed, ``CounterTransfer.transfer),
      (``CounterTransfer.transfer, ``FlowOwnership.verified),
      (``FlowOwnership.verified, ``UPred.ownM_update_frame),
      (``CounterTransfer.transfer, ``Solver.Resource.Shared.stateInterp_update),
      (``Solver.Resource.Shared.stateInterp_update, ``Solver.Resource.Shared.view_update),
      (``Solver.Resource.Shared.view_update, ``UPred.ownM_update_frame),
      (``CounterTransfer.transfer, ``CounterTransfer.moves),
      (``CounterTransfer.moves, ``Solver.Resource.counter_valid),
      (``CounterTransfer.moves, ``MoverLogic.right_commute_state)] do
    let some (.thmInfo th) := env.find? src | throwError "missing theorem {{src}}"
    unless th.value.getUsedConstants.contains target do
      throwError "missing proof dependency {{src}} -> {{target}}"
"""


def replay(elf, ir, pack, work):
    work = work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    (work / "counter.json").unlink(missing_ok=True)
    image = linked_array.Elf(elf)
    if image.kind != 2:
        raise ValueError("expected a fixed-address ELF executable")
    header, loads, _ = translated.layout(image.data)
    pack_data = pack.read_bytes()
    total, rows = candidates(ir, summary.load_pack(pack))
    proof = work / "Counter.lean"
    receipts = []
    with proof.open("w") as out:
        out.write(HEADER)
        for row, (obj, key, dst) in rows:
            proposal = prefix(image, loads, row["name"], obj)
            if proposal is None:
                continue
            i = len(receipts)
            out.write(certificate(i, row, key, dst, proposal))
            fn, counter, chunks, *_ = proposal
            receipts.append(dict(symbol=row["name"], ir_hash=row["ir_hash"], pc=hex(fn["addr"]),
                                 size=fn["size"], counter=obj, slot=hex(counter["addr"]),
                                 bytes=bytes(sum(chunks, [])).hex(), resource=key,
                                 theorem=f"counter{i}", residual=[]))
    if receipts:
        translated.compile_image(elf, work, header, loads)
        translated.check_proof(work, proof)
    if elf.read_bytes() != image.data or pack.read_bytes() != pack_data:
        raise ValueError("inputs changed during replay")
    report = dict(property="Guarded SSA counter balance on the nonzero, nonwrapping return",
                  unit="distinct SSA function", elf_sha256=sha256(image.data).hexdigest(),
                  pack_sha256=sha256(pack_data).hexdigest(), proof_sha256=sha256(proof.read_bytes()).hexdigest(),
                  preconditions=["live CPU at entry", "0 < GS word < 2^64 - 1"],
                  preemption="acquire/release adequacy between selected instructions; outside "
                             "steps are assumed to keep this CPU's registers, the text and the word",
                  tiers=dict(Extracted=total, LocallyCertified=len(receipts),
                             ConditionallyMachineVerified=len(receipts),
                             ClosedForProperty=len(receipts)), receipts=receipts)
    (work / "counter.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    for arg in ("ir", "pack", "work"):
        parser.add_argument("--" + arg, type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(replay(**vars(args))))
