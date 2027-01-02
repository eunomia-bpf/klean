#!/usr/bin/env python3
"""Project LLVM control flow using explicit declarative resource packs.

Without a pack, calls and assembly have no resource effects. Every defined
function is scanned; no target symbol names or resource classes are inferred.
Generated certificates use the same guarded checker as the incremental cache.
"""
import argparse
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "extractor", "llvm"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import extract as K  # noqa: E402


def read_ir(build_dir, work_dir):
    """Refresh C translation units sequentially; reject stale or partial inputs."""
    os.makedirs(work_dir, exist_ok=True)
    with open(os.path.join(build_dir, "compile_commands.json")) as src:
        cc = json.load(src)
    paths = []
    seen = set()
    for entry in cc:
        if not entry["file"].endswith(".c"):
            continue
        path = K.ll_path(work_dir, entry)
        if path in seen:
            raise ValueError(f"nonunique IR path: {path}")
        seen.add(path)
        paths.append(path)
        directory = os.path.join(build_dir, entry.get("directory", ""))
        command = entry.get("arguments", entry.get("command"))
        rc, err = K.emit_ll(command, directory, path)
        if rc:
            if os.path.exists(path):
                os.unlink(path)
            raise ValueError(f"IR emission failed for {entry['file']}: {err}")
    return paths


def cfg_of_fn(fn):
    """Lift terminator edges without assigning target-dependent effects."""
    labels = [l for l, _ in fn["blocks"]]
    idx = {l: i for i, l in enumerate(labels)}
    edges = []
    actions = []
    for bi, (lbl, insns) in enumerate(fn["blocks"]):
        lbl_n = lbl.lstrip("%")
        bi_n = idx.get(lbl_n, bi)
        has_ret = False
        for ins in insns:
            op = ins.get("op")
            if op in ("br", "cbr", "switch", "callbr", "ret", "unreachable"):
                if op == "br":
                    t = ins["target"].lstrip("%")
                    if t in idx:
                        edges.append((bi_n, idx[t]))
                elif op == "cbr":
                    for key in ("t", "f"):
                        t = ins[key].lstrip("%")
                        if t in idx:
                            edges.append((bi_n, idx[t]))
                elif op == "switch":
                    t = ins.get("default", "").lstrip("%")
                    if t in idx:
                        edges.append((bi_n, idx[t]))
                    for _, c in ins.get("cases", []):
                        c = c.lstrip("%")
                        if c in idx:
                            edges.append((bi_n, idx[c]))
                elif op == "callbr":
                    for t in [ins.get("t", "")] + list(ins.get("other", [])):
                        t = t.lstrip("%")
                        if t in idx:
                            edges.append((bi_n, idx[t]))
                elif op == "ret":
                    has_ret = True
        if has_ret:
            actions.append((bi_n, "ret"))
    return {"n": len(labels), "edges": sorted(set(edges)), "actions": actions,
            "entry": 0}


def lean_cfg(name, cfg):
    es = ", ".join(f"({a}, {b})" for a, b in cfg["edges"])
    acs = ", ".join(f"({b}, {json.dumps(a)})" for b, a in cfg["actions"])
    return (f"def cfg_{name} : Cfg := {{ n := {cfg['n']}, entry := {cfg['entry']}, "
            f"edges := [{es}], actions := [{acs}] }}")


def main():
    from pathlib import Path
    import summary

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build-dir", help="build directory with compile_commands.json")
    ap.add_argument("--work-dir", default="/tmp/klean_ll")
    ap.add_argument("--pack", type=Path, help="declarative resource and target conventions")
    ap.add_argument("--loop-visits", type=int,
                    help="visits for the residual path search (default 384, 0 keeps only static and inductive bounds)")
    ap.add_argument("--step-only", action="store_true",
                    help="audit step bounds, private sentinels and in-unit calls with --cutpoints. "
                         "With zero visits, retry open cycles with explicit address arithmetic.")
    ap.add_argument("--cutpoints", type=Path, help="replay forward SSA certificates into JSON and JSONL")
    ap.add_argument("--snapshot-build", type=Path, help="identify existing IR by compilation database")
    ap.add_argument("--reduced-product", action="store_true",
                    help="infer and replay defined selector and store certificates on emitted SSA")
    ap.add_argument("--out-lean", default=None)
    ap.add_argument("--json", default=None)
    ap.add_argument("--emit-lean", help="directory for certificate shards")
    ap.add_argument("--shard-size", type=int, default=100)
    ap.add_argument("--only", default=None, help="substring filter on .ll path")
    ap.add_argument("--limit", type=int, default=0)
    args = ap.parse_args()
    if args.snapshot_build and not args.cutpoints:
        ap.error("--snapshot-build requires --cutpoints")
    if args.cutpoints and args.reduced_product:
        ap.error("choose --cutpoints or --reduced-product")
    if args.step_only and not args.cutpoints:
        ap.error("--step-only requires --cutpoints")
    if args.loop_visits is not None and (not args.cutpoints or args.loop_visits < 0):
        ap.error("--loop-visits requires --cutpoints and a nonnegative visit budget")
    if args.cutpoints:
        import forward
        if args.build_dir or args.limit or args.only:
            ap.error("--cutpoints uses a complete existing --work-dir snapshot")
        report = forward.replay(Path(args.work_dir), args.snapshot_build, args.cutpoints,
                                loop_visits=args.loop_visits, step_only=args.step_only)
        print(json.dumps(report))
        return 0
    if args.reduced_product and (args.out_lean or args.pack):
        ap.error("--reduced-product uses --emit-lean and takes no resource pack")
    if args.shard_size < 1:
        ap.error("--shard-size must be positive")
    try:
        rules = summary.load_pack(args.pack) if args.pack else {}
    except (OSError, ValueError) as err:
        ap.error(f"--pack: {err}")
    if args.build_dir:
        files = read_ir(args.build_dir, args.work_dir)
    else:
        files = sorted(Path(args.work_dir).rglob("*.ll"))
    if args.only:
        files = [f for f in files if args.only in str(f)]
    if args.limit:
        files = files[:args.limit]

    if args.reduced_product:
        import reduced_product
        return reduced_product.solve(files, args.shard_size, args.json, args.emit_lean)

    header = "import EnvSpec.FlowScan\nopen Klean.Flow\nset_option maxRecDepth 100000\n"
    verdicts, pending = [], []
    nsh = 0
    certified = 0
    combined = open(args.out_lean, "w") if args.out_lean else None
    if combined:
        combined.write(header)

    def flush():
        nonlocal nsh
        if pending and args.emit_lean:
            out = Path(args.emit_lean)
            out.mkdir(parents=True, exist_ok=True)
            (out / f"Shard{nsh}.lean").write_text(header + "".join(pending))
            nsh += 1
        pending.clear()

    try:
        for path in files:
            for row in summary.summarize(Path(path).read_text(), rules):
                proof = row["proof"]
                if row["status"] == "inactive":
                    continue
                verdicts.append(dict(file=str(path), fn=row["name"], verdict=row["status"],
                                     certified=proof is not None))
                if proof is not None:
                    if combined:
                        combined.write(summary.render_scan(certified, proof))
                    if args.emit_lean:
                        pending.append(summary.render_scan(len(pending), proof))
                        if len(pending) == args.shard_size:
                            flush()
                    certified += 1
        flush()
    finally:
        if combined:
            combined.close()
    bad = [v for v in verdicts if v["verdict"] != "candidate"]
    report = dict(total=len(verdicts), ok=len(verdicts)-len(bad), certified=certified,
                  suspects=bad, verdicts=verdicts)
    if args.json:
        Path(args.json).write_text(json.dumps(report, indent=1))
    print(f"{len(verdicts)} resource CFGs from {len(files)} files, "
          f"candidates={certified} inconclusive={len(bad)} shards={nsh}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
