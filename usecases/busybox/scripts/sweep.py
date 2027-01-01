#!/usr/bin/env python3
"""Build and replay an upstream BusyBox release against the shared musl build."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from build import HERE, MUSL, PIN, build_target, digest

ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "solver/isa"))
import linked_array
from elf_projection import copy_entries
from imports import replay as replay_imports

BIN = ROOT / ".lake/build/bin"
SOLVE = BIN / "klean-solve"


def run(*args, cwd=ROOT, **kwargs):
    return subprocess.run(args, check=True, cwd=cwd, **kwargs)


def load(path):
    return json.loads(path.read_text())


def dynamic_symbols(path, imported):
    lines = run("readelf", "-W", "--dyn-syms", path, capture_output=True, text=True).stdout
    return {cols[7]: cols[3] for line in lines.splitlines()
            if len(cols := line.split()) >= 8 and cols[0].removesuffix(":").isdigit()
            and (cols[6] == "UND") == imported}


def check_echo_trace(trace, stdout):
    # With -xx every byte is hex escaped and -a 0 disables column padding.
    payload = "".join(f"\\x{byte:02x}" for byte in stdout)
    write = f'write(1, "{payload}", {len(stdout)}) = {len(stdout)}'
    calls = trace.read_text().splitlines()
    if calls != [write, "exit_group(0) = ?"]:
        raise ValueError(f"unexpected echo syscall trace in {trace}")
    return calls


def runtime(image, loader, trace=None):
    dynamic = run("readelf", "-Wd", image, capture_output=True, text=True).stdout
    needed = [line.split("[")[1].split("]")[0] for line in dynamic.splitlines() if "(NEEDED)" in line]
    imports = dynamic_symbols(image, True)
    exports = dynamic_symbols(loader, False)
    if needed != ["libc.so"] or not imports or not imports.items() <= exports.items():
        raise ValueError("dynamic imports do not match the musl build")
    # Invoke this precise loader even on hosts without a system musl install.
    env = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
    applets = run(loader, image, "--list", env=env, capture_output=True, text=True).stdout.splitlines()
    prefix = []
    if trace is not None:
        prefix = ["strace", "-qq", "-a", "0", "-xx", "-s", "64",
                  "-e", "trace=write,writev,exit,exit_group", "-o", trace, "--"]
    echo = run(*prefix, loader, image, "echo", "hello", "world", env=env, capture_output=True)
    if echo.stdout != b"hello world\n" or echo.stderr:
        raise ValueError("unexpected echo output")
    return dict(applets=applets, echo_stdout=echo.stdout.decode(),
                echo_syscalls=check_echo_trace(trace, echo.stdout) if trace is not None else None,
                musl_version=MUSL["version"], needed=needed,
                imported_functions=sorted(k for k, v in imports.items() if v == "FUNC"),
                other_imports={k: v for k, v in imports.items() if v != "FUNC"})


def extract(build, work):
    ir = work / "ir"
    ir.mkdir()
    run(BIN / "klean-extract", "llvm", "--build-dir", build, "--work-dir", ir,
        "--jobs", "4", "--json", work / "extract.json", "--asm-jsonl", work / "sites.jsonl",
        "--layout-jsonl", work / "layouts.jsonl")
    inventory = load(work / "extract.json")
    commands = load(build / "compile_commands.json")
    assembly = [Path(c["file"]).name for c in commands if c["file"].endswith((".s", ".S"))]
    units = list(ir.rglob("*.ll"))
    functions = sum(line.startswith("define ") for p in units for line in p.read_text().splitlines())
    if not (len(commands) - len(assembly) == len(units) == inventory["tus_parsed"]
            and functions == inventory["functions_total"] == inventory["functions_extracted"]):
        raise ValueError("incomplete LLVM inventory")
    return dict(c_units=len(units), standalone_assembly=assembly, functions=functions,
                unknown_ops=inventory["ops_unknown"], inline_asm=inventory["inline_asm_calls"])


def flow(work, functions):
    ir = work / "ir"
    run(SOLVE, "flow", "scc", "--work-dir", ir, "--json", work / "scc.json")
    graph = load(work / "scc.json")
    stats, rows = graph["stats"], graph["rows"]
    if not stats["replayed"] or len(rows) != functions:
        raise ValueError("incomplete call graph replay")
    sites = [dict(caller=row["name"], block=s["block"], index=s["index"],
                  targets=[rows[i]["name"] for i in s["targets"]])
             for row in rows for s in row["sites"] if s["indirect"]]
    return dict(scc=stats, indirect_sites=sites)


def selectors(build, work):
    ir = work / "ir"
    run(SOLVE, "flow", "--work-dir", ir, "--snapshot-build", build,
        "--cutpoints", work / "cutpoints.json")
    run(SOLVE, "flow", "--work-dir", ir, "--reduced-product", "--json", work / "reduced.json")
    reduced = load(work / "reduced.json")
    reduced.pop("functions")
    if reduced.pop("ir_sha256") != {str(p): digest(p) for p in ir.rglob("*.ll")}:
        raise ValueError("reduced product used a different snapshot")
    return dict(cutpoints=load(work / "cutpoints.json"), reduced_product=reduced)


def linked(image, work, *, pair_build=None):
    pairing = [] if pair_build is None else ["--ssa-dir", work / "ir", "--snapshot-build", pair_build]
    run(SOLVE, "asm", "--linked", image, *pairing, "--json", work / "linked.json")
    report = load(work / "linked.json")
    entries = report.pop("entries")
    closed = {r["address"] for r in entries if r.get("residual") == []
              or r.get("boundary", {}).get("residual") == []
              or r.get("frame", {}).get("residual") == []}
    closed.update(copy_entries(report, entries))
    frames = [r["frame"] for r in entries if r.get("frame", {}).get("residual") == []]
    for cut, prop in [(False, "through_return"), (True, "syscall_cut")]:
        if sum(f["syscall_cut"] == cut for f in frames) != report["frame"][prop]["ClosedForProperty"]:
            raise ValueError("inconsistent linked stack receipts")
    if (report["sha256"] != digest(image) or report["LinkedBinaryClosed"] != len(closed)
            or len(entries) != report["tiers"]["Extracted"]):
        raise ValueError("inconsistent linked receipts")
    return report


def match_dispatch(table, graph):
    targets = {s["name"] for s in table["destinations"]}
    # A matching target set is a cross-check, not a proof of caller behavior.
    sites = [site for site in graph["indirect_sites"] if set(site["targets"]) == targets]
    if not sites:
        raise ValueError("no SCC site with the linked table's targets")
    return dict(table, matching_scc_sites=sites)


def ranges(image, work):
    manifest = work / "regions.jsonl"
    with manifest.open("w") as out:
        run(sys.executable, "extractor/elf/extract_asm_regions.py", "--functions", image, stdout=out)
    sha = digest(image)
    regions = [json.loads(line) for line in manifest.read_text().splitlines()]
    if not regions or any(r["sha256"] != sha for r in regions):
        raise ValueError("wrong or empty ELF inventory")
    result = {}
    for option, prop in [("--direction", "Direction"), ("--whole", "Control")]:
        proof = work / f"{prop}.proof"
        with proof.open("w") as out, (work / f"{prop}.log").open("w") as log:
            run("lake", "env", "lean", "--run", "tests/binary/check.lean", option,
                image, manifest, stdout=out, stderr=log)
        # The generator only proposes ranges. Count audited theorems after replay.
        with proof.open() as stream:
            run("lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin", stdin=stream)
        lines = proof.read_text().splitlines()
        count = sum(line.startswith("theorem range") for line in lines)
        if count > len(regions) or count != sum("Klean.constantOk" in line for line in lines):
            raise ValueError("inconsistent range receipts")
        result[prop] = dict(Extracted=len(regions), LocallyCertified=count,
                            ConditionallyMachineVerified=count, ClosedForProperty=count)
    return result


def sweep(root, musl, work, *, trace_echo=False):
    build, image, loader = build_target(root, musl, work)
    inputs = [image, loader, build / ".config", build / "compile_commands.json",
              build / "busybox_unstripped.map"]
    before = {p.name: digest(p) for p in inputs}
    trace = work / "echo.strace" if trace_echo else None
    report = dict(release=PIN, musl_release=MUSL, sha256=before, runtime=runtime(image, loader, trace),
                  config=[s for s in (build / ".config").read_text().splitlines() if s.startswith("CONFIG_")],
                  clang=run("clang", "--version", capture_output=True, text=True).stdout.splitlines()[0])
    inventory = extract(build, work)
    snapshot = {p: digest(p) for p in (work / "ir").rglob("*.ll")}
    report["llvm"] = inventory | flow(work, inventory["functions"]) | selectors(build, work)
    report["linked"] = linked(image, work, pair_build=build)
    report["LinkedBinaryClosed"] = report["linked"]["LinkedBinaryClosed"]
    table, report["function_relocations"] = linked_array.replay_with_imports(
        image, work / "ir", "applet_main", loader, work, report["runtime"]["imported_functions"])
    if (table["sha256"] != before["busybox"] or table["ir_sha256"] not in snapshot.values()
            or len(table["destinations"]) != len(report["runtime"]["applets"])):
        raise ValueError("dispatch inventory disagrees with the build")
    report["dispatch_table"] = match_dispatch(table, report["llvm"])
    report["sized_ranges"] = ranges(image, work)
    report["range_scope"] = {
        "Direction": "DF discipline from a clear direction flag on entry",
        "Control": "Local successor and exit discipline on ready instructions",
        "unit": "sized ELF .text range at its linked address before dynamic loading",
    }
    report["open_obligations"] = [
        "Compiler and linker correspondence, runtime relocations, table protection and caller index selection",
        "musl implementation contracts and Linux syscall entry, handlers and return",
        "Hardware execution, page tables, interrupts, console routing and UART trace",
    ]
    if (before != {p.name: digest(p) for p in inputs}
            or snapshot != {p: digest(p) for p in (work / "ir").rglob("*.ll")}):
        raise ValueError("inputs changed during verification")
    (work / "coverage.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def summary(report):
    llvm, elf = report["llvm"], report["linked"]
    print("BusyBox SHA-256", report["sha256"]["busybox"])
    print("Imported musl functions", len(report["runtime"]["imported_functions"]))
    print("Applets", *report["runtime"]["applets"])
    print("Echo stdout", repr(report["runtime"]["echo_stdout"]))
    for call in report["runtime"]["echo_syscalls"] or []:
        print("Observed on host", call)
    properties = {
        "SCC ReadOnly": llvm["scc"]["read_only"]["after"],
        "SCC StepBound": llvm["scc"]["step_bound"]["after"],
        **llvm["cutpoints"],
        "ReducedProduct": llvm["reduced_product"]["tiers"],
        "Caller store payloads": llvm["reduced_product"]["defined_stores"]["tiers"],
        "Function relocation to executable definition": report["function_relocations"]["tiers"],
        "Linked pushes": elf["tiers"],
        "Linked stack through return": elf["frame"]["through_return"],
        "Linked stack to syscall": elf["frame"]["syscall_cut"],
        **{f"Linked {k}": elf["boundary"][k] for k in ("ret", "tail", "syscall")},
        "Initial dispatch slots": report["dispatch_table"]["tiers"],
        "Dispatch slots after function relocations": report["dispatch_table"]["preservation"]["tiers"],
        "Dispatch code fetch after function relocations": report["dispatch_table"]["code_fetch"]["tiers"],
        **report["sized_ranges"],
    }
    if fetch := report["function_relocations"].get("code_fetch"):
        properties["Provider code fetch through installed function slots"] = fetch["tiers"]
    if memory := report["function_relocations"].get("memory_preservation"):
        properties["Joint load layout preserved outside import slots"] = memory["tiers"]
    if joint := report["dispatch_table"].get("installed_fetch"):
        properties["Dispatch slots in the same memory as installed imports"] = joint["tiers"]
    if stages := report["function_relocations"].get("partial_fetch"):
        properties["Function slots at every installation boundary"] = stages["tiers"]
    tiers = ("Extracted", "LocallyCertified", "ConditionallyMachineVerified", "ClosedForProperty")
    print("Property", *tiers, sep="\t")
    for prop, values in properties.items():
        print(prop, *(values[t] for t in tiers), sep="\t")
    print("LinkedBinaryClosed", report["LinkedBinaryClosed"])
    for gap in report["open_obligations"]:
        print("Open", gap)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--target-dir", type=Path, required=True)
    ap.add_argument("--musl-dir", type=Path, help="defaults to the sibling musl-1.2.5 directory")
    ap.add_argument("--trace-echo", action="store_true",
                    help="check the host echo write and exit_group calls with strace")
    args = ap.parse_args()
    root = args.target_dir.resolve()
    musl = (args.musl_dir or root.parent / ("musl-" + MUSL["version"])).resolve()
    if root.is_relative_to(ROOT) or musl.is_relative_to(ROOT) or root == musl:
        ap.error("use distinct target directories outside the checkout")
    root.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="run-", dir=root))
    print("Report directory", work, flush=True)
    summary(sweep(root, musl, work, trace_echo=args.trace_echo))


if __name__ == "__main__":
    main()
