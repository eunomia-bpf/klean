"""Propose and kernel-check whole-body budgets, keeping the entire denominator."""
import argparse
from collections import Counter
from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "usecases/linux/scripts"), str(ROOT / "solver/flow")]
import forward
import reduced_product as rp
import ssa
import pricing


def candidate(unit, fn, exclude, form, visits, offset=None):
    code = rp.declaration(fn).removesuffix("\n")
    if rp.extract.has_extram(code) or rp.extract.UNSUPPORTED in code or rp.extract.unresolved(code):
        return
    if offset:
        plan = offset(fn)
        if not plan:
            return
        ops = [i for _, body in fn["blocks"] for i in body]
        if any(i["op"] == "call_asm" or i.get("indirect") for i in ops):
            plan["returning"] = True
        calls = plan.get("returning") or any(
            i["op"] == "call" and "checked" not in i and not forward.intrinsic(i) for i in ops)
        kind = "CallerBound" if calls else "StepBound"
    else:
        plans = forward.step_plans(fn, visits, True)
        if not plans:
            return
        (kind, plan), = plans.items()
        if not isinstance(plan, dict) or not plan.get("induction"):
            return
    if kind == "CallerBound":
        if exclude and exclude(fn):
            return
        if (levels := forward.local_cycles(fn)) is not None:
            plan["localCycles"] = levels
    if form:
        plan[form] = True
    return code, dict(unit=unit, name=fn["name"], plans={kind: plan},
                      ssa_sha256=sha256(code.encode()).hexdigest())


def score(item):
    plans = item[1]["plans"]
    plan, = plans.values()
    return ("StepBound" in plans, plan.get("ranking") == "lexicographic",
            "localCycles" in plan, "byteLoops" not in plan, bool(plan.get("induction")))


def transfer_score(row):
    if not row:
        return False, False, False
    plans = row["plans"]
    plan, = plans.values()
    internal = "StepBound" in plans
    return internal, plan.get("ranking") == "lexicographic", internal or "localCycles" in plan


def transfers(best, unit, fn, expanded, exclude):
    """Try pricing byte accesses within a surrounding loop, retaining
    only an improvement in internal or nested coverage."""
    current = transfer_score(best[1] if best else None)
    if current[1]:
        return best
    for explicit, source in [(False, fn), (True, expanded)]:
        moved = pricing.moves(source)
        copied = rp.byte_loops(moved or source)
        lowered = copied or moved
        if not lowered:
            continue
        for method in (None, ssa.offset_plan, pricing.offset, pricing.selective):
            item = candidate(unit, lowered, exclude, None, 0, offset=method)
            if not item:
                continue
            value = transfer_score(item[1])
            if value > current and (value[0] or value[1]):
                plan, = item[1]["plans"].values()
                if moved:
                    plan["moveLoops"] = True
                if copied:
                    plan["byteLoops"] = True
                if explicit:
                    plan["explicitAddresses"] = True
                best, current = item, value
            if value[1]:
                break
        if current[1]:
            break
    return best


def primary(unit, fn, expanded, exclude, visits):
    best = candidate(unit, fn, exclude, None, visits)
    if not best and expanded["blocks"] != fn["blocks"]:
        best = candidate(unit, expanded, exclude, "explicitAddresses", visits)
    if not best:
        best = candidate(unit, fn, exclude, None, visits, offset=ssa.offset_plan)
    if lowered := rp.byte_loops(fn):
        other = candidate(unit, lowered, exclude, "byteLoops", visits)
        if other and (not best or score(other) > score(best)):
            best = other
    if not best:
        for form, form_fn in [(None, fn), ("explicitAddresses", expanded)]:
            best = candidate(unit, form_fn, exclude, form, visits, offset=pricing.offset)
            if best:
                break
    return best


def improve(best, unit, fn, expanded, exclude):
    has_transfer = any((i.get("callee") or "").startswith(("llvm.memset.", "llvm.memcpy.", "llvm.memmove."))
                       for _, _, i in rp.extract.instructions(fn))
    if has_transfer:
        best = transfers(best, unit, fn, expanded, exclude)
    current = transfer_score(best[1] if best else None)
    if current[1]:
        return best
    for method in (pricing.selective, pricing.single):
        for form, source in [(None, fn), ("explicitAddresses", expanded)]:
            variants = [(source, {})]
            if has_transfer and method is pricing.single:
                moved = pricing.moves(source)
                copied = rp.byte_loops(moved or source)
                if moved or copied:
                    flags = {k: True for k, v in [("moveLoops", moved), ("byteLoops", copied)] if v}
                    variants.append((copied or moved, flags))
            for variant, flags in variants:
                item = candidate(unit, variant, exclude, form, 0, offset=method)
                if item:
                    value = transfer_score(item[1])
                    if value[1] and value > current:
                        next(iter(item[1]["plans"].values())).update(flags)
                        return item
    return best


def propose(ir, output, visits):
    counts = {}
    with (output / "inventory.jsonl").open("w") as inventory, (output / "plans.jsonl").open("w") as out:
        for unit, path in rp.cache.inputs(ir, None):
            stats = counts.setdefault(unit.split("/")[0], Counter())
            stats["files"] += 1
            source = path.read_text()
            expanded = {v["name"]: v for v in rp.extract.iter_functions(source, expand_addresses=True)}
            exclude = rp.extract.repeated_returns(source)
            for fn in rp.extract.iter_functions(source):
                stats["extracted"] += 1
                if not forward.cyclic(fn):
                    continue
                stats["cyclic"] += 1
                identity = sha1(rp.extract.canon_fn(fn).encode()).hexdigest()[:16]
                print(json.dumps(dict(unit=unit, name=fn["name"], ir_hash=identity)), file=inventory)
                alt = expanded[fn["name"]]
                best = primary(unit, fn, alt, exclude, visits)
                best = improve(best, unit, fn, alt, exclude)
                if best:
                    print(json.dumps(best, ensure_ascii=False), file=out)
    print(counts, flush=True)
    (output / "counts.json").write_text(json.dumps(counts, indent=2) + "\n")


def emit(batch):
    code, n = [forward.HEADER], 0
    for i, (definition, row) in enumerate(batch):
        name = f"Input{i}.fn_{rp.extract.lean_symbol(row['name'])}"
        code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n")
        (kind, plan), = row["plans"].items()
        if "flow" in plan:
            code.append(ssa.offset_certificate(n, name, plan, caller=kind == "CallerBound"))
        else:
            code.append(forward.statement(n, name, kind, plan))
        n += 1
        if "localCycles" in plan:
            ns = "Solver.Certificate.LoopBound"
            code.append(f"theorem cert_{n} : {ns}.LocalCycles {name} := "
                        f"{ns}.localCycles_of_check (levels := {forward.pairs(plan['localCycles'])}) "
                        "(by decide +kernel)\n")
            n += 1
    return "".join(code), n


def retry(ir, row):
    # A large arithmetic table may exceed the replay heap. The alternative
    # must still establish the whole-body property on its own declaration.
    plan, = row["plans"].values()
    unit = row["unit"]
    source = (ir / unit).read_text()
    exclude = rp.extract.repeated_returns(source)
    def extract(expanded):
        return next(f for f in rp.extract.iter_functions(source, expand_addresses=expanded)
                    if f["name"] == row["name"])
    fn = extract(False)
    if plan.get("byteLoops") or plan.get("moveLoops"):
        prior = primary(unit, fn, extract(True), exclude, 0)
        if prior and prior[1]["ssa_sha256"] != row["ssa_sha256"]:
            return prior
    if "flow" not in plan:
        return candidate(unit, fn, exclude, None, 0, offset=ssa.offset_plan)


def replay(batch, out, ir):
    try:
        rp.cache.run_lean(*emit(batch), 4096)
    except subprocess.CalledProcessError:
        if len(batch) == 1:
            row = batch[0][1]
            if alternative := retry(ir, row):
                replay([alternative], out, ir)
            else:
                print("Open", row["unit"], row["name"], flush=True)
        else:
            mid = len(batch) // 2
            replay(batch[:mid], out, ir)
            replay(batch[mid:], out, ir)
        return
    for _, row in batch:
        print(json.dumps(row, ensure_ascii=False), file=out, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ir", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--loop-visits", type=int, choices=[0], default=0)
    parser.add_argument("--phase", choices=["propose", "check", "all"], default="all")
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True)
    if args.phase != "check":
        propose(args.ir, args.output, args.loop_visits)
    if args.phase != "propose":
        with (args.output / "plans.jsonl").open() as source, (args.output / "checked.jsonl").open("w") as out:
            for batch in rp.cache.shards(map(json.loads, source), 12):
                replay(batch, out, args.ir)
