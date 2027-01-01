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


# Compute only the entry facts needed by selectors or a successor.
# Lean rechecks each edge and each instruction on the emitted function.
def entry_facts(fn):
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

    blocks_in = {}
    pending = set(blocks)
    reads = False
    while pending:
        label = pending.pop()
        body = blocks[label]
        term = body[-1]
        regs = needed[label].copy()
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
            if op == "freeze":
                continue
            if any(ins.get("flags", {}).get(flag) for flag in ("nsw", "nuw", "nneg", "disjoint")):
                return None
            if op in scalar:
                fields = ("lhs", "rhs")
            elif op in ("udiv", "urem"):
                # Match the emitted width. A nonzero literal can truncate to zero.
                rhs = "1" if ins["rhs"] == "true" else ins["rhs"]
                width = int(flow_summary.extract.iw(ins.get("ty"), 32)) or 32
                if (ins.get("flags", {}).get("exact") or
                        not re.fullmatch(r"-?\d+", rhs) or int(rhs) % (1 << width) == 0):
                    return None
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
        for pred in preds[label]:
            if not regs.issubset(needed[pred]):
                needed[pred].update(regs)
                pending.add(pred)
        blocks_in[label] = regs
    return [(label, sorted(n[1:] for n in blocks_in[label]))
            for label in blocks if blocks_in[label]], reads


def replay(work, build, pack, lock, extract, units):
    llvm = flow_summary.extract
    data = flow_summary.read_pack(pack)
    rules = llvm.asm_global_rules(data["asm_globals"]) if "asm_globals" in data else {}
    pending = extract["function_hashes"].copy()
    totals = Counter()
    path = work / "dispatch.jsonl"

    def candidates():
        for unit, source in flow_cache.inputs(work / "ir", build):
            for fn in llvm.iter_functions(source.read_text(), asm_rules=rules):
                key = quote(fn["name"], safe="$") + "@" + unit
                ir_hash = sha1(llvm.canon_fn(fn).encode()).hexdigest()[:16]
                if pending.pop(key, None) != ir_hash:
                    raise ValueError("dispatch replay identity mismatch: " + key)
                counts = Counter(i["op"] for _, _, i in llvm.instructions(fn))
                if not (counts["cbr"] or counts["switch"]):
                    continue
                totals["with_dispatch"] += 1
                proof = entry_facts(fn)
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
                            switches=counts["switch"], incoming=facts,
                            residual=["softwareContract"] if reads else [])
                yield code, data

    header = ("import Solver.EndToEnd.Dispatch\n"
              "open Klean.Llvm Solver.EndToEnd.Dispatch\nset_option maxRecDepth 100000\n")
    with lock.open("a") as guard, path.open("w") as receipts:
        for batch in flow_cache.shards(candidates(), 32):
            chunks = [header]
            for i, (code, row) in enumerate(batch):
                facts = ", ".join(f"({json.dumps(label)}, {json.dumps(xs)})"
                                  for label, xs in row["incoming"])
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
                with_dispatch=totals["with_dispatch"],
                tiers=tiers(len(extract["function_hashes"]), totals))


def tiers(total, counts):
    return dict(Extracted=total, LocallyCertified=counts["proved"],
                ConditionallyMachineVerified=counts["proved"],
                ClosedForProperty=counts["closed"])
