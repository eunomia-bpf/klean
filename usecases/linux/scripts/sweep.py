#!/usr/bin/env python3
"""Replay a whole-build Flow property and account for separate assembly debt."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[3]
BIN = ROOT / ".lake/build/bin"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def ledger(work, extract, asm):
    sites = work / "sites.jsonl"
    if digest(sites) != asm["input_sha256"]:
        raise ValueError("assembly stream changed")
    totals, groups, kinds = Counter(), Counter(), Counter()
    prefix, after, locked = Counter(), set(), Counter()
    receipts = Counter()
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
            if fn not in after:
                prefix[category] += 1
            if site["callbr"]:
                after.add(fn)
            totals[category] += 1
            kinds[site["kind"]] += 1
            if site["kind"].startswith("x86Lock"):
                locked[category] += 1
            if category == "PrivAsmTCB":
                groups[row["debt"]] += 1
            elif category != "emptyMemoryClobber":
                names = {n for edge in row.get("cfg", []) for n in edge["instructions"]}
                if row["instruction"]:
                    names.add(row["instruction"])
                if not names or any(asm["instructions"][n].get("theorem") != n for n in names):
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
                tiers=dict(Extracted=total, LocallyCertified=certified,
                           ConditionallyMachineVerified=0, ClosedForProperty=0),
                sites=total, through_first_callbr=prefix.total(), after_first_callbr=total-prefix.total(),
                counts=asm["counts"], primary_debt=groups, MissingBinaryBinding=total,
                locked_templates=locked.total(), locked_by_category=locked,
                certificates=len(receipts))


def coverage(work, extract, cold, warm):
    ids, statuses = set(), Counter()
    with (work / "graph.jsonl").open() as rows:
        for line in rows:
            row = json.loads(line)
            key = quote(row["name"], safe="$") + "@" + row["unit"]
            if key in ids:
                raise ValueError("duplicate function: " + key)
            ids.add(key)
            statuses[row["status"]] += 1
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
    # This pipeline produces no machine or transitive property proof receipts.
    return dict(Extracted=len(ids), LocallyCertified=statuses["candidate"],
                ConditionallyMachineVerified=0, ClosedForProperty=0)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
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
    inputs = [build / "compile_commands.json", build / ".config", pack]
    before = {str(p): digest(p) for p in inputs}
    revision = subprocess.check_output(["git", "-C", src, "rev-parse", "HEAD"], text=True).strip()
    common = ["--build-dir", build, "--work-dir", work / "ir", "--pack", pack]
    subprocess.run([BIN / "klean-extract", "llvm", *common, "--jobs", "1",
                    "--asm-jsonl", work / "sites.jsonl", "--json", work / "extract.json"],
                   cwd=ROOT, check=True)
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
    extract = json.loads((work / "extract.json").read_text())
    asm = json.loads((work / "asm.json").read_text())
    if before != {str(p): digest(p) for p in inputs}:
        raise ValueError("build or rules changed during replay")
    report = dict(revision=revision, inputs=before, property="Flow:" + pack.name, unit="function",
                  graph_sha256=graph_digest,
                  tiers=coverage(work, extract, *runs), flow_cold=runs[0], flow_warm=runs[1],
                  atomic_ops=extract["atomic_ops"], assembly=ledger(work, extract, asm),
                  sites_sha256=asm["input_sha256"])
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["tiers"]))


if __name__ == "__main__":
    main()
