"""Replay branch and switch selector definedness over a complete build."""
from collections import Counter
import fcntl
from hashlib import sha1, sha256
from io import StringIO
import json
from pathlib import Path
import re
import sys
from urllib.parse import quote

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "solver/flow"))
import cache as flow_cache
import summary as flow_summary


# Summarize the facts each predecessor must deliver to its successors.
# Lean rechecks each edge and each instruction on the emitted function.
def exit_facts(fn):
    blocks = dict(fn["blocks"])
    if "entry" not in blocks or len(blocks) != len(fn["blocks"]):
        return None
    terms = {"br", "cbr", "switch", "ret"}
    scalar = {"add", "sub", "mul", "and", "or", "xor", "icmp"}
    supported = scalar | {"shl", "lshr", "ashr", "udiv", "sdiv", "urem", "srem", "zext",
                          "sext", "trunc", "select", "gep", "load", "store", "alloca",
                          "phi", "freeze"}
    preds = {label: set() for label in blocks}
    needed = {label: set() for label in blocks}
    for label, body in blocks.items():
        if (not body or body[-1]["op"] not in terms or
                any(i["op"] not in supported or ("byte_offset" in i and i["byte_offset"] is None)
                    for i in body[:-1])):
            return None
        # Only the leading parallel copies share a predecessor snapshot.
        for left, right in zip(body, body[1:]):
            if right["op"] == "phi" and left["op"] != "phi":
                return None
        term = body[-1]
        edges = [term[k] for k in ("target", "t", "f", "default") if k in term]
        for dest in edges + [v for _, v in term.get("cases", [])]:
            target = dest.removeprefix("%")
            if target not in blocks:
                return None
            preds[target].add(label)

    def require(regs, val):
        if val.startswith("%"):
            regs.add(val)
            return True
        return (val.startswith("@") or val in ("true", "false", "null", "zeroinitializer")
                or re.fullmatch(r"-?\d+", val) is not None)

    pending = set(blocks)
    reads = False
    while pending:
        label = pending.pop()
        body = blocks[label]
        term = body[-1]
        regs = needed[label].copy()
        # Leading phis read a common snapshot, even across a loop back edge.
        # Keep each operand separate until all local definitions are removed.
        edge = {pred: set() for pred in preds[label]}
        if term["op"] in ("cbr", "switch") and not require(
                regs, term["cond"] if term["op"] == "cbr" else term["v"]):
            return None
        for ins in reversed(body[:-1]):
            name = ins.get("result")
            if name not in regs:
                continue
            regs.remove(name)
            op = ins["op"]
            if op == "load":
                reads = True
                continue
            if op in ("freeze", "alloca"):
                continue
            if op == "phi":
                inputs = {}
                for val, src in ins["incoming"]:
                    pred = "entry" if src == fn.get("entry_slot") else src.removeprefix("%")
                    if pred in inputs and inputs[pred] != val:
                        return None
                    inputs[pred] = val
                if label == "entry" or inputs.keys() != edge.keys() or not all(
                        require(edge[pred], val) for pred, val in inputs.items()):
                    return None
                continue
            if op == "gep":
                if not require(regs, ins["base"]) or ("byte_offset" not in ins and
                        not all(require(regs, v) for _, v in ins["steps"])):
                    return None
                continue
            if any(ins.get("flags", {}).values()):
                return None
            if op in ("shl", "lshr", "ashr"):
                width = int(flow_summary.extract.iw(ins["ty"], 32))
                if not ins["rhs"].isdigit() or int(ins["rhs"]) >= width:
                    return None
                fields = ("lhs",)
            elif op in scalar:
                fields = ("lhs", "rhs")
            elif op in ("zext", "sext", "trunc"):
                fields = ("v",)
            elif op == "select":
                fields = ("cond", "t", "f")
            else:
                return None
            if not all(require(regs, ins[key]) for key in fields):
                return None
        if label == "entry" and not regs.issubset(fn["pnames"]):
            return None
        for pred, operands in edge.items():
            operands.update(regs)
            if not operands.issubset(needed[pred]):
                needed[pred].update(operands)
                pending.add(pred)
    return [(label, sorted(n[1:] for n in needed[label]))
            for label in blocks if needed[label]], reads


def replay(work, build, pack, lock, extract, units):
    llvm = flow_summary.extract
    data = flow_summary.read_pack(pack)
    rules = llvm.asm_global_rules(data["asm_globals"]) if "asm_globals" in data else {}
    pending = extract["function_hashes"].copy()
    totals = Counter()
    syntax = {k: Counter() for k in ("certified", "uncertified")}
    path = work / "dispatch.jsonl"

    def candidates():
        for unit, source in flow_cache.inputs(work / "ir", build):
            for fn in llvm.iter_functions(source.read_text(), asm_rules=rules):
                key = quote(fn["name"], safe="$") + "@" + unit
                ir_hash = sha1(llvm.canon_fn(fn).encode()).hexdigest()[:16]
                if pending.pop(key, None) != ir_hash:
                    raise ValueError("dispatch replay identity mismatch: " + key)
                counts = Counter(i["op"] for _, _, i in llvm.instructions(fn))
                has_selector = bool(counts["cbr"] or counts["switch"])
                totals["with_dispatch"] += has_selector
                proof = exit_facts(fn) if has_selector else None
                group = syntax["uncertified" if proof is None else "certified"]
                for op in ("phi", "cbr", "switch"):
                    group[op] += counts[op]
                if proof is None:
                    continue
                facts, reads = proof
                out = StringIO()
                llvm.emit_lean_fn(out, fn)
                # The supported syntax has no assembly. Keep the function
                # declaration and omit the separate empty site inventory.
                code, sep, _ = out.getvalue().partition("\ndef asmSites_")
                if not sep:
                    raise ValueError("missing emitted function boundary: " + key)
                code += "\n"
                data = dict(unit=unit, name=fn["name"], ir_hash=ir_hash,
                            ssa_sha256=sha256(code.encode()).hexdigest(),
                            blocks=len(fn["blocks"]), branches=counts["cbr"],
                            switches=counts["switch"], phis=counts["phi"], outgoing=facts,
                            residual=["softwareContract"] if reads else [])
                yield code, data

    header = ("import Solver.EndToEnd.Dispatch\n"
              "open Klean.Llvm Solver.EndToEnd.Dispatch\nset_option maxRecDepth 100000\n")
    with lock.open("a") as guard, path.open("w") as receipts:
        for batch in flow_cache.shards(candidates(), 32):
            chunks = [header]
            for i, (code, row) in enumerate(batch):
                facts = ", ".join(f"({json.dumps(label)}, {json.dumps(xs)})"
                                  for label, xs in row["outgoing"])
                reads = "true" if row["residual"] else "false"
                name = f"Dispatch{i}.fn_{llvm.lean_symbol(row['name'])}"
                chunks.append(f"namespace Dispatch{i}\n{code}end Dispatch{i}\n"
                              f"theorem cert_{i} : Verified {name} {reads} :=\n"
                              f"  verified (facts := [{facts}]) (by decide +kernel)\n")
            fcntl.flock(guard, fcntl.LOCK_EX)
            try:
                flow_cache.run_lean("".join(chunks), len(batch), flow_cache.MEMORY_MIB)
            finally:
                fcntl.flock(guard, fcntl.LOCK_UN)
            for _, row in batch:
                for stats in (totals, units[row["unit"]].setdefault("dispatch", Counter())):
                    stats["proved"] += 1
                    stats["closed"] += not row["residual"]
                print(json.dumps(row), file=receipts)
    if pending:
        raise ValueError("incomplete dispatch replay")
    return dict(property="defined branch and switch selectors", unit="emitted SSA function",
                theorem="Solver.EndToEnd.Dispatch.verified",
                receipts_sha256=sha256(path.read_bytes()).hexdigest(),
                with_dispatch=totals["with_dispatch"], syntax=syntax,
                tiers=tiers(len(extract["function_hashes"]), totals))


def tiers(total, counts):
    return dict(Extracted=total, LocallyCertified=counts["proved"],
                ConditionallyMachineVerified=counts["proved"],
                ClosedForProperty=counts["closed"])
