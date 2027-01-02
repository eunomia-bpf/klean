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
import forward
import reduced_product
from reduced_product import TOTAL_INTRINSIC
import summary as flow_summary


# Lean looks up one cut per edge, so a very large function exhausts the kernel.
MAX_INTERVAL_BLOCKS = 256


CASTS = {"ptrtoint", "inttoptr"}


# LLVM range violations produce poison. The emitted call omits the
# attributes, so admit only the full population-count range.
def ranges_hold(ins):
    if "call_ranges" not in ins:
        return True
    intrinsic = TOTAL_INTRINSIC.fullmatch(ins["callee"])
    if not intrinsic or intrinsic[1] != "ctpop":
        return False
    natural = [intrinsic[2], "0", str(int(intrinsic[2]) + 1)]
    return all(r == natural for r in ins["call_ranges"])


# Whether the emitted instruction keeps the meaning of the source one.
def emitted_faithfully(ins):
    return (("byte_offset" not in ins or ins["byte_offset"] is not None)
            # Only casts over integral 64-bit pointers are emitted as integer casts.
            and (ins["op"] not in CASTS or "pointer_bits" in ins))


# The interval search does not say which results a selector rests on, so
# every instruction in the function must be admissible.
def interval_facts(fn):
    if (len(fn["blocks"]) > MAX_INTERVAL_BLOCKS
            or any(i["op"] == "call_asm" or not emitted_faithfully(i) or not ranges_hold(i)
                   for _, body in fn["blocks"] for i in body)):
        return None
    return reduced_product.infer(fn)


# Compute only the entry facts needed by selectors or a successor.
# Lean rechecks each edge and each instruction on the emitted function.
# A selector that needs the result of a non-intrinsic call sets `answered`,
# which makes the certificate rest on a contract for call results.
# A needed phi asks each predecessor for its incoming value and is listed in
# `joins`, which Lean checks on every edge into the block.
def entry_facts(fn):
    blocks = dict(fn["blocks"])
    if "entry" not in blocks or len(blocks) != len(fn["blocks"]):
        return None
    terms = {"br", "cbr", "switch", "ret", "unreachable"}
    entry = fn.get("entry_slot")
    scalar = {"add", "sub", "mul", "and", "or", "xor", "icmp"}
    shifts = {"shl", "lshr", "ashr"}
    supported = scalar | shifts | CASTS | {"udiv", "sdiv", "urem", "srem", "zext",
                          "sext", "trunc", "select", "gep", "load", "store", "alloca",
                          "phi", "freeze", "call", "call_asm"}
    pairs = {i["result"] for block in blocks.values() for i in block if "checked" in i}
    preds = {label: set() for label in blocks}
    needed = {label: set() for label in blocks}
    for label, body in blocks.items():
        if (not body or body[-1]["op"] not in terms or
                any((i["op"] not in supported and not (
                    i["op"] == "extractvalue" and "idx" in i and i["v"] in pairs))
                    or ("byte_offset" in i and i["byte_offset"] is None and "indexed" not in i)
                    # Only casts over integral 64-bit pointers are emitted as integer casts.
                    or (i["op"] in CASTS and "pointer_bits" not in i)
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
    joins = {label: set() for label in blocks}
    pending = set(blocks)
    reads, answered = set(), False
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
            if op == "phi":
                # The entry block has no incoming edge to establish a value.
                if label == "entry":
                    return None
                joins[label].add(name)
                for value, source in ins["incoming"]:
                    # Name the predecessor as the emitter does.
                    source = "entry" if source == entry else source.removeprefix("%")
                    wanted = set()
                    if source not in blocks or not require(wanted, value):
                        return None
                    if not wanted.issubset(needed[source]):
                        needed[source].update(wanted)
                        pending.add(source)
                continue
            if op == "load":
                reads.add(name[1:])
                continue
            # Mirror Dispatch.answered: intrinsics are effects of the caller.
            if op == "call" and "checked" not in ins and (
                    ins.get("indirect") or
                    not (ins.get("callee") or "llvm.").startswith("llvm.")):
                answered = True
                continue
            if op in ("freeze", "alloca"):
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
            elif op in shifts:
                # An in-range literal amount and no exact flag keep the result a word.
                ty = re.fullmatch(r"i([1-9]\d*)", ins.get("ty") or "")
                if (ins.get("flags", {}).get("exact") or not ty
                        or not re.fullmatch(r"\d+", ins["rhs"])
                        or int(ins["rhs"]) >= int(ty[1])):
                    return None
                fields = ("lhs", "rhs")
            elif op in ("zext", "sext", "trunc") or op in CASTS:
                fields = ("v",)
            elif op == "gep":
                operands = [ins["base"]] + [v for _, v in ins.get("steps", [])]
                if not all(require(regs, v) for v in operands):
                    return None
                continue
            elif forward.intrinsic(ins) and TOTAL_INTRINSIC.fullmatch(ins["callee"]):
                if not ranges_hold(ins):
                    return None
                if not all(require(regs, v) for v in ins["args"]):
                    return None
                continue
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
            for label in blocks if blocks_in[label]], sorted(reads), answered, [
                (label, sorted(n[1:] for n in joins[label])) for label in blocks if joins[label]]


# Return the emitted definition and its receipt for one proposed function.
# Functions with calls use the machine in which every external call may return.
def candidate(unit, fn, returns_twice):
    llvm = flow_summary.extract
    counts = Counter(i["op"] for _, _, i in llvm.instructions(fn))
    # The return model does not cover a call that returns more than once.
    if (counts["call"] or counts["call_asm"]) and returns_twice:
        return None
    proof = entry_facts(fn)
    # Intervals follow phi copies and branch refinements and need no load
    # premise. Try them when the register search rejects the function or
    # needs a load premise; keep the cheaper register facts otherwise.
    cuts = None
    if proof is None or proof[1]:
        cuts = interval_facts(fn)
    if proof is None and cuts is None:
        return None
    facts, reads, answered, joins = ((), [], False, []) if cuts is not None else proof
    out = StringIO()
    llvm.emit_lean_fn(out, fn)
    # Keep the complete emitted body, including assembly calls. Only the
    # separate site inventory is outside the SSA property.
    code, sep, _ = out.getvalue().partition("\ndef asmSites_")
    # Placeholder instructions have no interval semantics to lean on.
    if cuts is not None and "Instr.extram" in code:
        return None
    if not sep:
        raise ValueError("missing emitted function boundary: " + fn["name"])
    code += "\n"
    # Checked arithmetic is emitted as an instruction, not as a call.
    # Arbitrary returns cover assembly too. Its result is never a word fact.
    returning = any(i["op"] in ("call", "call_asm") and "checked" not in i
                    for _, _, i in llvm.instructions(fn))
    residual = ["softwareContract"] if reads or answered else []
    return code, dict(**({"cuts": reduced_product.certificate(cuts)} if cuts is not None else {}),
                      unit=unit, name=fn["name"],
                      ssa_sha256=sha256(code.encode()).hexdigest(),
                      blocks=len(fn["blocks"]), branches=counts["cbr"],
                      switches=counts["switch"], incoming=facts, returning=returning,
                      required_loads=reads, assembly_calls=counts["call_asm"],
                      loads=bool(reads), call_results=answered, joins=joins, residual=residual)


def certificates(batch):
    llvm = flow_summary.extract
    chunks = ["import Solver.Llvm.ReducedProduct\n"
              "open Klean.Llvm Solver.EndToEnd.Dispatch\nset_option maxRecDepth 100000\n"]
    def table(rows):
        return ", ".join(f"({json.dumps(label)}, {json.dumps(xs)})" for label, xs in rows)

    for i, (code, row) in enumerate(batch):
        facts = table(row["incoming"])
        suffix, joins = (("Joins", f" (joins := [{table(row['joins'])}])") if row["joins"]
                         else ("", ""))
        reads = "true" if row["loads"] else "false"
        name = f"Dispatch{i}.fn_{llvm.lean_symbol(row['name'])}"
        goal, rule = (("VerifiedDefinedCalls", "verifiedDefinedCalls") if row["call_results"]
                      else ("VerifiedReturning", "verifiedReturning") if row["returning"]
                      else ("Verified", "verified"))
        if "cuts" in row:
            chunks.append(f"namespace Dispatch{i}\n{code}end Dispatch{i}\n"
                          f"theorem cert_{i} : {goal} {name} false :=\n"
                          f"  Reduced.{rule} (cs := {row['cuts']}) (by decide +kernel)\n")
            continue
        if row["required_loads"]:
            reads += f' (some {json.dumps(row["required_loads"])})'
            if not suffix:
                rule += "Slice"
        chunks.append(f"namespace Dispatch{i}\n{code}end Dispatch{i}\n"
                      f"theorem cert_{i} : {goal} {name} {reads} :=\n"
                      f"  {rule}{suffix} (facts := [{facts}]){joins} (by decide +kernel)\n")
    return "".join(chunks)


def replay(work, build, pack, lock, extract, units):
    llvm = flow_summary.extract
    data = flow_summary.read_pack(pack)
    rules = llvm.asm_global_rules(data["asm_globals"]) if "asm_globals" in data else {}
    pending = extract["function_hashes"].copy()
    totals = Counter()
    path = work / "dispatch.jsonl"

    def candidates():
        for unit, source in flow_cache.inputs(work / "ir", build):
            text = source.read_text()
            returns_twice = re.search(r"\breturns_twice\b", text) is not None
            for fn in llvm.iter_functions(text, asm_rules=rules):
                key = quote(fn["name"], safe="$") + "@" + unit
                ir_hash = sha1(llvm.canon_fn(fn).encode()).hexdigest()[:16]
                if pending.pop(key, None) != ir_hash:
                    raise ValueError("dispatch replay identity mismatch: " + key)
                if not any(i["op"] in ("cbr", "switch")
                           for _, _, i in llvm.instructions(fn)):
                    continue
                totals["with_dispatch"] += 1
                item = candidate(unit, fn, returns_twice)
                if item is not None:
                    item[1]["ir_hash"] = ir_hash
                    yield item

    with lock.open("a") as guard, path.open("w") as receipts:
        for batch in flow_cache.shards(candidates(), 32):
            code = certificates(batch)
            fcntl.flock(guard, fcntl.LOCK_EX)
            try:
                flow_cache.run_lean(code, len(batch), flow_cache.MEMORY_MIB)
            finally:
                fcntl.flock(guard, fcntl.LOCK_UN)
            for _, row in batch:
                for stats in (totals, units[row["unit"]].setdefault("dispatch", Counter())):
                    stats["proved"] += 1
                    stats["closed"] += not row["residual"]
                totals["interval_proved"] += "cuts" in row
                if row["returning"]:
                    totals["returning_proved"] += 1
                    totals["returning_closed"] += not row["residual"]
                totals["call_results"] += row["call_results"]
                print(json.dumps(row), file=receipts)
    if pending:
        raise ValueError("incomplete dispatch replay")
    return dict(property="defined branch and switch selectors", unit="emitted SSA function",
                theorem="Solver.EndToEnd.Dispatch.verified",
                conditional_theorem="Solver.EndToEnd.Dispatch.verifiedSlice",
                returning_conditional_theorem="Solver.EndToEnd.Dispatch.verifiedReturningSlice",
                returning_theorem="Solver.EndToEnd.Dispatch.verifiedReturning",
                call_results_theorem="Solver.EndToEnd.Dispatch.verifiedDefinedCalls",
                call_results=totals["call_results"],
                returning=dict(LocallyCertified=totals["returning_proved"],
                               ClosedForProperty=totals["returning_closed"]),
                interval_theorem="Klean.Llvm.Reduced.verified",
                interval_returning_theorem="Klean.Llvm.Reduced.verifiedReturning",
                intervals=totals["interval_proved"],
                receipts_sha256=sha256(path.read_bytes()).hexdigest(),
                with_dispatch=totals["with_dispatch"],
                tiers=tiers(len(extract["function_hashes"]), totals))


def tiers(total, counts):
    return dict(Extracted=total, LocallyCertified=counts["proved"],
                ConditionallyMachineVerified=counts["proved"],
                ClosedForProperty=counts["closed"])
