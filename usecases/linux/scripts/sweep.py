#!/usr/bin/env python3
"""Replay a whole-build Flow property and account for separate assembly debt."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[3]
BIN = ROOT / ".lake/build/bin"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def debt(reason, text):
    """Primary triage only. Classifying a site never discharges it."""
    if reason in {"call", "callbr", "alternatives"}:
        return "ControlFlowLiftingDebt"
    if reason in {"target", "empty-other", "empty-with-operands"}:
        return "MissingBinaryBinding"
    if reason in {"sti", "cli"} or re.search(r"\b(?:pushf|popf|iret)[ql]?\b", text):
        return "MissingInterruptSemantics"
    if re.match(r"\s*(?:in|out)s?[bwl]\b", text):
        return "MissingDeviceSemantics"
    if reason in {"control-register", "rdmsr", "wrmsr"} or re.search(
            r"\b(?:invlpg|invpcid|lgdt|lidt|ltr|lldt|swapgs|hlt|rdpkru|wrpkru)\b", text):
        return "MissingPrivilegeSemantics"
    return "IsaContractDebt"


def ledger(work, extract, asm):
    sites = work / "sites.jsonl"
    if digest(sites) != asm["input_sha256"]:
        raise ValueError("assembly stream changed")
    totals, groups, kinds = Counter(), Counter(), Counter()
    prefix, after = 0, set()
    with sites.open() as raw, (work / "asm-index.jsonl").open() as index:
        for line, mapped in zip(raw, index, strict=True):
            site, row = json.loads(line), json.loads(mapped)
            key = json.dumps(site, sort_keys=True, separators=(",", ":")).encode()
            if sha256(key).hexdigest() != row["site_sha256"]:
                raise ValueError("assembly mapping mismatch")
            fn = site["source"], site["function"]
            prefix += fn not in after
            if site["callbr"]:
                after.add(fn)
            totals[row["category"]] += 1
            kinds[site["kind"]] += 1
            if row["category"] == "PrivAsmTCB":
                groups[debt(row["reason"], re.sub(r"\\(?:09|0a)", " ", site["text"].lower()))] += 1
    total = totals.total()
    if (total != extract["inline_asm_calls"] or total != asm["counts"]["sites"]
            or totals != Counter({k: v for k, v in asm["counts"].items() if k != "sites"})
            or prefix != asm["through_first_callbr"]["sites"] or kinds != extract["asm_kinds"]
            or groups.total() != totals["PrivAsmTCB"]):
        raise ValueError("assembly denominators disagree")
    return dict(sites=total, through_first_callbr=prefix, after_first_callbr=total-prefix,
                primary_debt=groups, locked_templates=sum(
                    v for k, v in kinds.items() if k.startswith("x86Lock")))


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
    for run in (cold, warm):
        if (run["functions"] != len(ids) or run["units"] != extract["tus_parsed"]
                or run["failed_shards"] or run["candidate"] != statuses["candidate"]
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
        runs.append(json.loads((work / f"flow-{name}.log").read_text().splitlines()[-1]))
    subprocess.run([*solve, "asm", work / "sites.jsonl", "--json", work / "asm.json",
                    "--mapping", work / "asm-index.jsonl"], cwd=ROOT, check=True)
    extract = json.loads((work / "extract.json").read_text())
    asm = json.loads((work / "asm.json").read_text())
    if before != {str(p): digest(p) for p in inputs}:
        raise ValueError("build or rules changed during replay")
    report = dict(revision=revision, inputs=before, property="Flow:" + pack.name,
                  tiers=coverage(work, extract, *runs), flow_cold=runs[0], flow_warm=runs[1],
                  atomic_ops=extract["atomic_ops"], assembly=ledger(work, extract, asm),
                  sites_sha256=asm["input_sha256"])
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["tiers"]))


if __name__ == "__main__":
    main()
