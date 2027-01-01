#!/usr/bin/env python3
"""Replay whole-build Flow and access order properties and account for separate assembly debt."""
import argparse
import fcntl
import sys
from collections import Counter
from hashlib import sha1, sha256
from io import StringIO
import json
from pathlib import Path
from sys import executable
import re
import subprocess
import time
import tomllib
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[3]
BIN = ROOT / ".lake/build/bin"
sys.path.insert(0, str(ROOT / "solver/flow"))
import cache as flow_cache
import summary as flow_summary


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def local_tiers(total, replayed):
    return dict(Extracted=total, LocallyCertified=replayed,
                ConditionallyMachineVerified=0, ClosedForProperty=0)


def partition(src, build, manifest):
    scopes = tomllib.loads(manifest.read_text())["scopes"]
    groups = {key: dict(units=0, functions=Counter(), assembly=Counter(), debt=Counter(),
                        clobbers=Counter(), locked=Counter()) for key in [*scopes, "other"]}
    units = {}
    for entry in json.loads((build / "compile_commands.json").read_text()):
        unit = entry["file"]
        if unit.endswith((".s", ".S")):
            continue
        hits = [k for k, rule in scopes.items() if Path(unit).is_relative_to(src / rule["prefix"])]
        if len(hits) > 1 or unit in units:
            raise ValueError(f"ambiguous compilation unit: {unit}")
        group = groups[hits[0] if hits else "other"]
        group["units"] += 1
        units[unit] = group
    for group in groups.values():
        group.update(later=Counter(), later_debt=Counter(), locked_kinds={})
    return groups, units


def ledger(work, extract, asm, units):
    sites = work / "sites.jsonl"
    if digest(sites) != asm["input_sha256"]:
        raise ValueError("assembly stream changed")
    totals, groups, kinds = Counter(), Counter(), Counter()
    prefix, after, locked = Counter(), set(), Counter()
    receipts, later_debt = Counter(), Counter()
    with sites.open() as raw, (work / "asm-index.jsonl").open() as index:
        for line, mapped in zip(raw, index, strict=True):
            site, row = json.loads(line), json.loads(mapped)
            key = json.dumps(site, sort_keys=True, separators=(",", ":")).encode()
            if sha256(key).hexdigest() != row["site_sha256"]:
                raise ValueError("assembly mapping mismatch")
            fn = site["source"], site["function"]
            if any(row[k] != site[k] for k in ("source", "function", "block", "index")):
                raise ValueError("assembly identity mismatch")
            category = row["category"]
            if row["binary_binding"] != "MissingBinaryBinding":
                raise ValueError("unexpected binary binding")
            scope = units[site["source"]]
            scope["assembly"][category] += 1
            clobber = "memory" in site["clobbers"]
            if row["compiler_barrier"] != clobber or (category == "emptyMemoryClobber" and not clobber):
                raise ValueError("compiler barrier mismatch")
            if clobber:
                scope["clobbers"][category] += 1
            if fn not in after:
                prefix[category] += 1
            else:
                owner = units[site["source"]]
                owner["later"][category] += 1
                if category == "PrivAsmTCB":
                    later_debt[row["debt"]] += 1
                    owner["later_debt"][row["debt"]] += 1
            if site["callbr"]:
                after.add(fn)
            totals[category] += 1
            kinds[site["kind"]] += 1
            if site["kind"].startswith("x86Lock"):
                scope["locked"][category] += 1
                locked[category] += 1
                counts = scope["locked_kinds"].setdefault(site["kind"], Counter())
                counts[category] += 1
            if category == "PrivAsmTCB":
                scope["debt"][row["debt"]] += 1
                groups[row["debt"]] += 1
            elif category != "emptyMemoryClobber":
                names = {n for edge in row.get("cfg", []) for n in edge["instructions"]}
                if row["instruction"]:
                    names.add(row["instruction"])
                if not names or any(asm["instructions"][n].get("theorem") != n or
                                    asm["instructions"][n].get("effect") != n + "Effect" for n in names):
                    raise ValueError("missing canonical instruction receipt")
                receipts.update(names)
    total = totals.total()

    def matches(counts, expected):
        return counts.total() == expected["sites"] and counts == Counter(
            {k: v for k, v in expected.items() if k != "sites"})

    certified = total - totals["PrivAsmTCB"] - totals["emptyMemoryClobber"]
    if (total != extract["inline_asm_calls"] or total != asm["MissingBinaryBinding"]
            or not matches(totals, asm["counts"]) or not matches(prefix, asm["through_first_callbr"])
            or kinds != extract["asm_kinds"] or groups.total() != totals["PrivAsmTCB"]
            or groups != asm["residual_debt"] or len(receipts) != asm["certificates"]
            or receipts != {k: v["sites"] for k, v in asm["instructions"].items() if "theorem" in v}):
        raise ValueError("assembly denominators or receipts disagree")
    # Empty compiler barriers are recognized syntactically without an instruction theorem.
    return dict(property=asm["coverage"]["property"], unit="inline assembly site",
                tiers=local_tiers(total, certified), through_first_callbr_counts=prefix,
                after_first_callbr_counts=totals - prefix,
                sites=total, through_first_callbr=prefix.total(), after_first_callbr=total-prefix.total(),
                counts=asm["counts"], primary_debt=groups, MissingBinaryBinding=total,
                callbr_partition=callbr_partition(totals, totals - prefix, later_debt),
                locked_templates=locked.total(), locked_by_category=locked,
                certificates=len(receipts))


def machine_certificate(i, proof):
    """Replay the scanned invariant and audit the resulting machine theorem."""
    cfg, _, entry, post = proof
    checked = f"Local.cert_{i}"
    if flow_summary.has_guards(cfg):
        checked = f"(Bool.and_eq_true_iff.mp {checked}).1"
    return ("namespace Local\n" + flow_summary.render_scan(i, proof) + "end Local\n"
            f"theorem cert_{i} : Solver.EndToEnd.Flow.Verified Local.cfg_f{i} "
            f"{json.dumps(entry)} {json.dumps(post)} :=\n"
            f"  Solver.EndToEnd.Flow.verified (by decide +kernel) {checked}\n")


def machine_replay(work, build, pack, lock):
    """Reconstruct every candidate from the frozen IR, independently of cache hits."""
    rules = flow_summary.load_pack(pack)

    def records():
        for unit, path in flow_cache.inputs(work / "ir", build):
            for row in flow_summary.summarize(path.read_text(), rules):
                yield unit, row

    def candidates():
        with (work / "graph.jsonl").open() as stream:
            for line, (unit, row) in zip(stream, records(), strict=True):
                saved = json.loads(line)
                if unit != saved["unit"] or any(saved[k] != row[k] for k in
                                                ("name", "ir_hash", "status", "spec_hash")):
                    raise ValueError("machine replay does not match the Flow graph")
                if row["status"] == "candidate":
                    yield unit, row["name"], row["proof"]

    verified = set()
    header = "import Solver.EndToEnd.Flow\n" + flow_cache.SCAN_HEADER
    with lock.open("a") as guard:
        for batch in flow_cache.shards(candidates(), 64):
            code = header + "".join(machine_certificate(i, proof)
                                    for i, (_, _, proof) in enumerate(batch))
            fcntl.flock(guard, fcntl.LOCK_EX)
            try:
                flow_cache.run_lean(code, len(batch), flow_cache.MEMORY_MIB)
            finally:
                fcntl.flock(guard, fcntl.LOCK_UN)
            verified.update((unit, name) for unit, name, _ in batch)
    return verified


def coverage(work, extract, cold, warm, units, verified):
    pending = verified.copy()
    ids, statuses = set(), Counter()
    with (work / "graph.jsonl").open() as rows:
        for line in rows:
            row = json.loads(line)
            key = quote(row["name"], safe="$") + "@" + row["unit"]
            if key in ids:
                raise ValueError("duplicate function: " + key)
            ids.add(key)
            if row["status"] == "candidate":
                if (row["unit"], row["name"]) not in pending:
                    raise ValueError("missing machine certificate: " + key)
                pending.remove((row["unit"], row["name"]))
                group = units[row["unit"]]
                group["verified"] = group.get("verified", 0) + 1
            statuses[row["status"]] += 1
            units[row["unit"]]["functions"][row["status"]] += 1
    if (ids != extract["function_hashes"].keys() or len(ids) != extract["functions_total"]
            or len(ids) != extract["functions_extracted"]):
        raise ValueError("incomplete or mismatched extraction")
    if cold["hits"] or warm["hits"] != cold["checked"] or warm["unit_hits"] != cold["units"]:
        raise ValueError("expected cold proofs and warm receipts for the same units")
    for run in (cold, warm):
        if (run["functions"] != len(ids) or run["units"] != extract["tus_parsed"]
                or run["failed_shards"] or run["candidate"] != statuses["candidate"]
                or any(run.get(k, 0) != v for k, v in statuses.items())
                or run["candidate"] != run["checked"] + run["hits"]):
            raise ValueError("incomplete Flow replay")
    if pending:
        raise ValueError("unexpected machine certificates")
    return dict(local_tiers(len(ids), statuses["candidate"]),
                ConditionallyMachineVerified=len(verified))


def callbr_partition(sites, later, debt):
    """Account for the omitted suffix with the same receipt rule as the full stream."""
    if not later <= sites or debt.total() != later["PrivAsmTCB"]:
        raise ValueError("inconsistent post-callbr assembly counts")

    def tiers(counts):
        return local_tiers(counts.total(), counts.total() - counts["PrivAsmTCB"]
                           - counts["emptyMemoryClobber"])

    return dict(through_first=tiers(sites - later), after_first=tiers(later),
                after_first_debt=debt)


def locked_tiers(counts):
    """Same sites, two different obligations. Sequential replay cannot prove atomicity."""
    total = counts.total()
    receipts = total - counts["PrivAsmTCB"] - counts["emptyMemoryClobber"]
    return dict(sequential=local_tiers(total, receipts), concurrent=local_tiers(total, 0))


def check_locked(report, extract):
    assembly = report["assembly"]
    expected = {kind: n for kind, n in extract["asm_kinds"].items() if kind.startswith("x86Lock")}
    kinds = {}
    for scope in report["scopes"].values():
        rows = scope["locked_kinds"]
        if sum(rows.values(), Counter()) != scope["locked_by_category"]:
            raise ValueError("locked instruction categories disagree")
        for kind, counts in rows.items():
            kinds.setdefault(kind, Counter()).update(counts)
        scope["locked_kinds"] = {k: locked_tiers(v) for k, v in rows.items()}
    totals = sum(kinds.values(), Counter())
    if ({k: v.total() for k, v in kinds.items()} != expected
            or totals != assembly["locked_by_category"] or totals.total() != assembly["locked_templates"]):
        raise ValueError("locked instruction denominators disagree")
    assembly["locked_kinds"] = {k: locked_tiers(v) for k, v in kinds.items()}
    assembly["locked_tiers"] = locked_tiers(totals)


def check_partitions(report):
    assembly = report["assembly"]
    for key, expected in assembly["callbr_partition"].items():
        combined = sum((Counter(g["callbr_partition"][key])
                        for g in report["scopes"].values()), Counter())
        if combined != Counter(expected):
            raise ValueError(f"inconsistent callbr partition for {key}")
    for entry in [assembly, *report["scopes"].values()]:
        split = entry["callbr_partition"]
        full = entry["tiers"] if entry is assembly else entry["assembly"]
        if any(split["through_first"][key] + split["after_first"][key] != count
               for key, count in full.items()):
            raise ValueError("callbr tiers do not reconstruct the full stream")


def scoped_tiers(groups, extract):
    results = {}
    for name, data in groups.items():
        funcs, sites = data["functions"], data["assembly"]
        # Memory clobbers can also occur on locked instructions and on
        # unresolved sites. Keep these overlapping counts out of the tiers.
        if data["debt"].total() != sites["PrivAsmTCB"]:
            raise ValueError(f"inconsistent assembly debt in {name}")
        results[name] = dict(units=data["units"], statuses=funcs,
                             primary_debt=data["debt"], MissingBinaryBinding=sites.total(),
                             memory_clobbers_by_category=data["clobbers"],
                             locked_by_category=data["locked"],
                             locked_kinds=data["locked_kinds"],
                             access_order=access_tiers(funcs.total(), data.get("ordered", 0)),
                             functions=local_tiers(funcs.total(), funcs["candidate"]),
                             assembly=local_tiers(sites.total(), sites.total() - sites["PrivAsmTCB"]
                                                 - sites["emptyMemoryClobber"]))
        results[name]["functions"]["ConditionallyMachineVerified"] = data.get("verified", 0)
        results[name]["callbr_partition"] = callbr_partition(sites, data["later"], data["later_debt"])
    if sum(g["units"] for g in results.values()) != extract["tus_parsed"]:
        raise ValueError("incomplete compilation unit partition")
    return results


def access_plan(fn):
    """Propagate the possibility of a prior store to a fixed point at joins and loops."""
    edges, loads, pending = {}, set(), []
    counts = Counter()
    for label, body in fn["blocks"]:
        if label in edges or not body or body[-1]["op"] not in ("br", "cbr", "switch", "ret", "unreachable"):
            return None
        stored = False
        for ins in body[:-1]:
            op = ins["op"]
            if op in ("call", "call_asm", "extram", "invoke", "callbr"):
                return None
            if op == "load":
                if stored:
                    return None
                loads.add(label)
            elif op == "store":
                stored = True
            counts[op] += 1
        term = body[-1]
        targets = [term[k] for k in ("target", "t", "f", "default") if k in term]
        targets.extend(dst for _, dst in term.get("cases", []))
        edges[label] = [t.lstrip("%") for t in targets]
        if stored:
            pending.extend(edges[label])
    if ("entry" not in edges or not loads or not counts["store"]
            or any(t not in edges for row in edges.values() for t in row)):
        return None
    marked = set()
    while pending:
        label = pending.pop()
        if label in loads:
            return None
        if label not in marked:
            marked.add(label)
            pending.extend(edges[label])
    return sorted(marked), counts


def access_tiers(total, checked):
    return dict(Extracted=total, LocallyCertified=checked,
                ConditionallyMachineVerified=checked, ClosedForProperty=checked)


def access_replay(work, build, pack, lock, extract, units):
    """Audit complete emitted functions with both loads and stores."""
    llvm = flow_summary.extract
    data = llvm.read_pack(pack)
    rules = llvm.asm_global_rules(data["asm_globals"]) if "asm_globals" in data else {}
    pending = extract["function_hashes"].copy()
    receipts = work / "access-order.jsonl"

    def candidates():
        for unit, path in flow_cache.inputs(work / "ir", build):
            for fn in llvm.iter_functions(path.read_text(), asm_rules=rules):
                key = quote(fn["name"], safe="$") + "@" + unit
                if pending.pop(key, None) != sha1(llvm.canon_fn(fn).encode()).hexdigest()[:16]:
                    raise ValueError("access order input mismatch: " + key)
                plan = access_plan(fn)
                if plan is None:
                    continue
                marked, counts = plan
                out = StringIO()
                llvm.emit_lean_fn(out, fn)
                definition, marker, _ = out.getvalue().partition("\ndef asmSites_")
                if not marker or any(llvm.asm_sites(fn)):
                    raise ValueError("unexpected assembly in access order: " + key)
                if "Instr.extram " in definition or "Val.undef" in definition:
                    continue
                row = dict(unit=unit, name=fn["name"], marked=marked, blocks=len(fn["blocks"]),
                           loads=counts["load"], stores=counts["store"],
                           definition_sha256=sha256(definition.encode()).hexdigest())
                yield row, definition

    header = ("import Solver.EndToEnd.AccessOrder\nopen Klean.Llvm Solver.EndToEnd.AccessOrder\n"
              "set_option maxRecDepth 100000\n")
    checked = 0
    with lock.open("a") as guard, receipts.open("w") as stream:
        for batch in flow_cache.shards(candidates(), 32):
            code = [header]
            for i, (row, definition) in enumerate(batch):
                name = f'Input{i}.fn_{llvm.lean_symbol(row["name"])}'
                code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n"
                            f'theorem cert_{i} : Verified {name} := '
                            f'verified (m := {json.dumps(row["marked"])}) (by decide +kernel)\n')
            fcntl.flock(guard, fcntl.LOCK_EX)
            try:
                flow_cache.run_lean("".join(code), len(batch), flow_cache.MEMORY_MIB)
            finally:
                fcntl.flock(guard, fcntl.LOCK_UN)
            for row, _ in batch:
                group = units[row["unit"]]
                group["ordered"] = group.get("ordered", 0) + 1
                checked += 1
                print(json.dumps(row, sort_keys=True), file=stream)
    if pending:
        raise ValueError("missing functions in access order replay")
    return dict(property="no subsequent LLVM read by the issuing CPU after a RAM or MMIO write",
                unit="emitted SSA function", theorem="Solver.EndToEnd.AccessOrder.verified",
                machine="Klean.Llvm.Effect.Hardware.machine", residual=[],
                tiers=access_tiers(extract["functions_extracted"], checked),
                receipts_sha256=digest(receipts))


def atomic_counts(extract):
    counts = {op: extract["op_counts"].get(op, 0) for op in ("atomicrmw", "cmpxchg", "fence")}
    if sum(counts.values()) != extract["atomic_ops"]:
        raise ValueError("LLVM atomic opcode counts disagree")
    return counts


# The extractor's atomic_ops metric covers three opcodes. Count the two
# atomic qualifiers separately in the same Clang textual modules.
ATOMIC = re.compile(rb'^[ \t]+(?:%[\w.$-]+ = )?(atomicrmw|cmpxchg|fence|load atomic|store atomic)\b', re.M)


def snapshot(work):
    hashes, counts = {}, Counter()
    for path in sorted((work / "ir").glob("*.ll")):
        data = path.read_bytes()
        hashes[path.name] = sha256(data).hexdigest()
        counts.update(m.decode() for m in ATOMIC.findall(data))
    return hashes, counts


def check_snapshot(work, original, extract):
    hashes, counts = original
    if len(hashes) != extract["tus_parsed"] or original != snapshot(work):
        raise ValueError("LLVM input set changed during replay")
    for op in ("atomicrmw", "cmpxchg", "fence"):
        if counts[op] != extract["op_counts"].get(op, 0):
            raise ValueError(f"LLVM opcode count mismatch: {op}")
    if sum(counts[k] for k in ("atomicrmw", "cmpxchg", "fence")) != extract["atomic_ops"]:
        raise ValueError("LLVM atomic total mismatch")
    encoded = json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode()
    return dict(units=len(hashes), sha256=sha256(encoded).hexdigest(),
                atomic_loads=counts["load atomic"], atomic_stores=counts["store atomic"])


def transaction(src, build, work, pack):
    """Only include a fresh replay. The extra unit is outside the build counts."""
    out = work / "driver"
    subprocess.run([executable, Path(__file__).with_name("driver.py"),
                    "--source-dir", src, "--build-dir", build, "--work-dir", out,
                    "--pack", pack], check=True)
    record = json.loads((out / "paths.json").read_text())
    if (any(digest(Path(path)) != value for path, value in record["inputs"].items())
            or record["replay_sha256"] != digest(out / "Replay.lean")
            or record["lock_ir_sha256"] != digest(out / "lock.ll")
            or any(digest(out / f"{key}.ll") != run["ir_sha256"]
                   for key, run in record["runs"].items())):
        raise ValueError("transaction artifacts changed during replay")
    return record


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--driver-pack", type=Path, help="also replay a separate driver transaction")
    ap.add_argument("--build-dir", required=True, type=Path)
    ap.add_argument("--source-dir", required=True, type=Path)
    ap.add_argument("--work-dir", required=True, type=Path)
    ap.add_argument("--pack", type=Path, default=ROOT / "tests/extractor/preempt.toml")
    ap.add_argument("--lock", required=True, type=Path)
    args = ap.parse_args()
    src, build, work, pack = (p.resolve() for p in
                              (args.source_dir, args.build_dir, args.work_dir, args.pack))
    if any(work.is_relative_to(p) for p in (src, build, ROOT)):
        ap.error("use a new external scratch directory")
    work.mkdir(parents=True, exist_ok=False)
    started = time.monotonic()
    manifest = ROOT / "usecases/linux/packs/sweep.toml"
    inputs = [build / "compile_commands.json", build / ".config", pack, manifest]
    before = {str(p): digest(p) for p in inputs}
    groups, units = partition(src, build, manifest)
    revision = subprocess.check_output(["git", "-C", src, "rev-parse", "HEAD"], text=True).strip()
    common = ["--build-dir", build, "--work-dir", work / "ir", "--pack", pack]
    subprocess.run([BIN / "klean-extract", "llvm", *common, "--jobs", "1",
                    "--asm-jsonl", work / "sites.jsonl", "--json", work / "extract.json"],
                   cwd=ROOT, check=True)
    original = snapshot(work)
    solve = ["flock", args.lock.resolve(), BIN / "klean-solve"]
    runs = []
    for name in ("cold", "warm"):
        with (work / f"flow-{name}.log").open("w") as log:
            subprocess.run([*solve, "cache", *common, "--jobs", "2", "--cache", work / "flow.sqlite",
                            "--graph-jsonl", work / "graph.jsonl"], cwd=ROOT, stdout=log, check=True)
        if name == "cold":
            graph_digest = digest(work / "graph.jsonl")
        elif graph_digest != digest(work / "graph.jsonl"):
            raise ValueError("Flow graph changed during replay")
        runs.append(json.loads((work / f"flow-{name}.log").read_text().splitlines()[-1]))
    subprocess.run([*solve, "asm", work / "sites.jsonl", "--json", work / "asm.json",
                    "--mapping", work / "asm-index.jsonl"], cwd=ROOT, check=True)
    verified = machine_replay(work, build, pack, args.lock)
    if graph_digest != digest(work / "graph.jsonl"):
        raise ValueError("Flow graph changed during machine replay")
    extract = json.loads((work / "extract.json").read_text())
    order = access_replay(work, build, pack, args.lock, extract, units)
    driver = transaction(src, build, work, args.driver_pack.resolve()) if args.driver_pack else None
    asm = json.loads((work / "asm.json").read_text())
    if revision != subprocess.check_output(["git", "-C", src, "rev-parse", "HEAD"], text=True).strip():
        raise ValueError("source revision changed during replay")
    if before != {str(p): digest(p) for p in inputs}:
        raise ValueError("build or rules changed during replay")
    report = dict(revision=revision, inputs=before, property="Flow:" + pack.name, unit="function",
                  graph_sha256=graph_digest, access_order=order,
                  tiers=coverage(work, extract, *runs, units, verified),
                  flow_machine=dict(theorem="Solver.EndToEnd.Flow.verified",
                                    property="block resource balance and exclusions",
                                    residual=["binaryBinding", "softwareContract"]),
                  flow_cold=runs[0], flow_warm=runs[1],
                  atomic_ops=extract["atomic_ops"], atomic_opcodes=atomic_counts(extract),
                  assembly=ledger(work, extract, asm, units), scopes=scoped_tiers(groups, extract),
                  elapsed_seconds=round(time.monotonic() - started, 2),
                  sites_sha256=asm["input_sha256"])
    for key in ("primary_debt", "locked_by_category", "memory_clobbers_by_category"):
        combined = sum((Counter(scope[key]) for scope in report["scopes"].values()), Counter())
        if key in report["assembly"] and combined != report["assembly"][key]:
            raise ValueError(f"subsystem totals disagree for {key}")
        report["assembly"][key] = combined
    for tier, total in report["tiers"].items():
        if sum(scope["functions"][tier] for scope in report["scopes"].values()) != total:
            raise ValueError(f"subsystem function totals disagree for {tier}")
    for tier, total in order["tiers"].items():
        if sum(scope["access_order"][tier] for scope in report["scopes"].values()) != total:
            raise ValueError(f"subsystem access order totals disagree for {tier}")
    report["ir"] = check_snapshot(work, original, extract)
    check_partitions(report)
    check_locked(report, extract)
    if driver is not None:
        report["transaction"] = driver
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["tiers"]))


if __name__ == "__main__":
    main()
