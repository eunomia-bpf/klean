"""Rebuild or compare the ledger using two completed --snapshot --json reports.

Run the Linux snapshot with --slot-elf vmlinux.o vmlinux. Run the musl
snapshot without --slot-elf. Supply those reports and the linked images:
  python3 tests/callgraph/coverage_ledger.py linux.json musl.json vmlinux libc.so linux-ir
Use --write to refresh the checked-in projection. The generic check covers
source boundaries. This comparison checks the individual receipts.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import textwrap

ROOT = Path(__file__).resolve().parents[2]
LEDGER = ROOT / "docs/indirect-scc-ledger.json"
sys.path.insert(0, str(ROOT / "solver/flow"))
import scc_summary as scc

SCOPE = {
    "linked": "Defined text symbol present by name. No SSA to binary equivalence claim.",
    "nesting": "Self calls in the SSA control projection. Other calls and inline assembly are atomic.",
    "structural": "A single checked acyclic relation covers every observed child and tail load, including after writes.",
    "reset": "Sequential guard, field loads and reset remain stable through recursive entry.",
    "return": "One concrete SSA execution with at least one child pop and a concrete outer result. No external oracle.",
    "family": "Zero-based index into families. Each target is a row in targets. Site IDs use implementation, block and instruction.",
    "binding": "Actual dispatch must select a listed implementation with matching ABI and code.",
    "initial": "Select the named initial slot and preserve its value through the load, including interference.",
    "receiver": "Receiver points to one listed object at the checked byte offset. Debug type guides search only.",
    "installed": "Same receiver and field. The named store reaches the load without replacement or interference.",
    "symbolic": "Supply symbolic import and selector bindings, including ownership for mutable slots. No ELF receipt.",
    "closed": "Every alternative in the SSA call machine, including nested calls. Does not certify the caller.",
    "own": "Returning invocation only. Excludes callees, assembly execution and device effects.",
    "frame": "Projected graph effects require execution and external bindings. Not a physical memory frame.",
    "footprint": "All reachable direct imports included. Ordinary shared stores resolve at the listed globals. "
                 "Listed inline templates are opaque events whose hardware and alias effects remain open.",
}


def check_live_order(report, directory):
    """Run a real recursive certificate twice, changing only block order."""
    rows = report["rows"]
    i = next(c["row"] for c in report["identities"]["recursive"] if c["tail_fields"] and c["return_witness"])
    row = rows[i]
    unit = row["unit"]
    body = next(r["body"][0] for r in scc.scan(unit, directory / unit, set(), {}) if r["name"] == row["name"])
    prelude = ("import Solver.CallGraph.SccSummary\nimport Solver.AxiomGate\nopen Klean.Llvm\n"
               f"namespace Input{i}\n{body}\nend Input{i}\n")
    p = row["ranked"]
    for valid, plan in [(True, p), (False, dict(p, order=list(reversed(p["order"]))))]:
        source = prelude + scc.render_ranked(rows, {i: plan})
        result = subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", "--stdin"],
                                input=source, text=True, capture_output=True, cwd=ROOT)
        log = result.stdout + result.stderr
        if valid and result.returncode:
            raise ValueError(log)
        if valid:
            continue
        if (result.returncode != 1 or "recursive proof failed" not in log or "is false" not in log or
              "recursive return failed" in log or any(message in log.lower() for message in
              ("out of memory", "killed", "stack overflow", "unknown identifier", "timeout"))):
            raise ValueError(log)
    print(row["name"], "accepted with child return, rejected reversed block order")


def project(report, image):
    rows, stats = report["rows"], report["stats"]
    if not stats["replayed"]:
        raise ValueError("expected a completed snapshot replay")
    symbols = subprocess.check_output(["nm", "-n", "--defined-only", image], text=True)
    text = {p[2] for line in symbols.splitlines() if len(p := line.split()) == 3 and p[1] in ("t", "T", "W", "w")}
    recursive, sites, families, targets = [], [], {}, {}
    for item in report["identities"]["recursive"]:
        i = item["row"]
        p = rows[i]["ranked"]
        residual = ["nesting"]
        if p["measure"] == "structural":
            residual.append("structural")
        if p["measure"].startswith(("field", "guarded")):
            residual.append("reset")
        recursive.append(dict(row=i, name=item["name"], implementation=item["implementation"],
                              linked=item["name"] in text, nesting=True, full_bound=bool(p["order"]),
                              measure=p["measure"], argument=p["arg"], fields=p.get("fields", []),
                              tail_fields=p.get("tail_fields", []), proof=f"Recursion.ranked{i}",
                              return_proof=f"Recursion.returns{i}" if "witness" in p else None,
                              witness=p.get("witness"), residual=residual))
    if (len({r["row"] for r in recursive}) != stats["ranked"]["depth"] or
            sum(r["full_bound"] for r in recursive) != stats["ranked"]["block_bound"] or
            sum(bool(r["return_proof"]) for r in recursive) != stats["ranked"]["returns"]):
        raise ValueError("inconsistent recursive coverage")
    for i, row in enumerate(rows):
        for k, site in enumerate(row["sites"]):
            js = site["targets"]
            if not site["indirect"] or not js:
                continue
            residual = ["binding"]
            family = dict(targets=js, initial=site["initial"], updates=site["updates"])
            if install := site.get("installation"):
                kind = "ELF installation"
                residual.append("installed")
                writer = rows[install["writer"]]
                family.update(writer=writer["name"], implementation=writer["implementation"],
                              field=install["field"], phi=install["phi"], footprint=site.get("footprint"))
                if footprint := family["footprint"]:
                    family["imports"] = [dict(row=j, name=rows[j]["name"], implementation=rows[j]["implementation"])
                                         for j in footprint["bodies"] if j not in js]
                records = install["records"]
            elif "relocations" in site:
                kind = "ELF initializer"
                residual.append("initial")
                family.update(slots=site["slots"])
                records = site["relocations"]
                if "receiver_type" in site:
                    family["receiver_type"] = site["receiver_type"]
                    residual.append("receiver")
            else:
                kind = "symbolic"
                residual.append("symbolic")
                records = []
            if kind != "symbolic" and (not records or set(site["initial"]) != set(js)):
                raise ValueError(f"incomplete ELF binding at {i}/{k}")
            if records:
                family["elf"] = [dict(target=j, section=r["rela"], index=r["index"],
                                      linked_offset=r["file_offset"], pc=r["function"][2])
                                 for j, r in zip(site["initial"], records, strict=True)]
            key = json.dumps(family, sort_keys=True)
            index = families.setdefault(key, len(families))
            for j in js:
                target = rows[j]
                targets[j] = dict(name=target["name"], implementation=target["implementation"],
                                  closed_steps=target.get("step_bound", {}).get("limit"),
                                  closed_read_only="read_only" in target, own_steps=target.get("own_steps"),
                                  own_read_only=target.get("own_read_only", False))
            steps = site.get("step_bound_discharged", False)
            quiet = site.get("read_only_discharged", False)
            for prop, flag in (("step_bound", steps), ("read_only", quiet)):
                if flag != (not site["needs_ownership"] and not scc.shares_candidates(row, site)
                            and all(prop in rows[j] for j in js)):
                    raise ValueError(f"inconsistent {prop} at {i}/{k}")
            if "footprint" in site:
                residual.append("footprint")
            write_frame = all("write" not in rows[j]["effects"] for j in js)
            resource_frame = all("resource" not in rows[j]["effects"] for j in js)
            if write_frame or resource_frame:
                residual.append("frame")
            sites.append(dict(id=f'{row["implementation"]}:{site["block"]}:{site["index"]}',
                              caller=row["name"], row=i, ordinal=k, binding=kind, family=index,
                              resolved="installation" not in site, closed_steps=steps, closed_read_only=quiet,
                              caller_read_only="read_only" in row, caller_step_bound="step_bound" in row,
                              own_steps=all("own_steps" in rows[j] for j in js),
                              own_read_only=all(rows[j].get("own_read_only", False) for j in js),
                              write_frame=write_frame, resource_frame=resource_frame,
                              closed_footprint="footprint" in site, residual=residual))
    if len({s["id"] for s in sites}) != len(sites) or sum(s["resolved"] for s in sites) != stats["resolved_indirect"]:
        raise ValueError("duplicate or missing site")
    for kind, totals in stats["indirect_properties"].items():
        subset = [s for s in sites if kind == "all" or s["binding"] ==
                  {"initializer": "ELF initializer", "installed": "ELF installation", "symbolic": "symbolic"}[kind]]
        if totals["sites"] != len(subset):
            raise ValueError(f"inconsistent {kind} count")
        for key in ("read_only", "step_bound", "caller_read_only", "caller_step_bound",
                    "own_steps", "own_read_only", "write_frame",
                    "resource_frame", "closed_footprint"):
            prop = {"read_only": "closed_read_only", "step_bound": "closed_steps"}.get(key, key)
            if totals[key] != sum(s[prop] for s in subset):
                raise ValueError(f"inconsistent {kind} {key}")
    summary = dict(nesting=len(recursive), full_bounds=sum(r["full_bound"] for r in recursive),
                   returns=sum(bool(r["return_proof"]) for r in recursive),
                   linked_nesting=sum(r["linked"] for r in recursive),
                   linked_bounds=sum(r["linked"] and r["full_bound"] for r in recursive),
                   linked_returns=sum(r["linked"] and bool(r["return_proof"]) for r in recursive),
                   indirect_calls=stats["indirect_sites"], **stats["indirect_properties"])
    return dict(summary=summary, recursive=recursive, targets=targets,
                families=[json.loads(key) for key in families], sites=sites)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("linux", "musl", "vmlinux", "libc", "ir"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    subprocess.run([sys.executable, "scripts/check_generic_only.py"], cwd=ROOT, check=True)
    linux = json.loads(args.linux.read_text())
    check_live_order(linux, args.ir)
    data = {"scope": SCOPE, "linux-7.4": project(linux, args.vmlinux),
            "musl-1.2.5": project(json.loads(args.musl.read_text()), args.libc)}
    if args.write:
        # Keep one identity per line for review.
        def pretty(value, pad):
            return textwrap.indent(json.dumps(value, indent=2), " " * pad).lstrip()

        lines = ['{', '  "scope": ' + pretty(SCOPE, 2)]
        for name, entry in list(data.items())[1:]:
            lines[-1] += ","
            lines.extend([f'  "{name}": {{', '    "summary": ' + pretty(entry["summary"], 4)])
            for key in ("recursive", "targets", "families", "sites"):
                values = entry[key]
                lines[-1] += ","
                mapping = isinstance(values, dict)
                lines.append(f'    "{key}": ' + ("{" if mapping else "["))
                lines.append(",\n".join("      " + (f'"{i}": ' if mapping else "") + json.dumps(v)
                                        for i, v in (values.items() if mapping else enumerate(values))))
                lines.append("    " + ("}" if mapping else "]"))
            lines.append("  }")
        LEDGER.write_text("\n".join(lines + ["}", ""]))
    if json.loads(LEDGER.read_text()) != json.loads(json.dumps(data)):
        raise SystemExit("ledger differs from the replay identities")
    for name, entry in list(data.items())[1:]:
        print(name, json.dumps(entry["summary"]))


if __name__ == "__main__":
    main()
